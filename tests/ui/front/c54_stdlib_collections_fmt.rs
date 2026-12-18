// RUN: rm -rf "%t" && mkdir -p "%t/crate/src" "%t/home"
// RUN: printf '[package]\nname = "c54_coll_fmt"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/crate/src/main.rs"
// RUN: sh -c 'set -eu; env PATH="/usr/bin:/bin" HOME="$HOME" NANORUST_HOME="$2/home" NANORUST_MAX_THREADS=2 CARGO_TARGET_DIR="$2/target" NANORUST_STORE="$2/store" "$1" build --manifest-path "$2/crate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/target/debug/c54_coll_fmt" | FileCheck "%s"
// CHECK: c54-stdlib-collections-fmt-ok

use core::fmt::{self, Debug, Write};
use std::collections::BTreeMap;

struct StackBuf<'a> {
    bytes: &'a mut [u8],
    offset: usize,
}

impl<'a> StackBuf<'a> {
    fn new(bytes: &'a mut [u8]) -> Self {
        Self { bytes, offset: 0 }
    }

    fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..self.offset]).unwrap()
    }
}

impl<'a> Write for StackBuf<'a> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.offset + s.len() > self.bytes.len() {
            Err(fmt::Error)
        } else {
            self.bytes[self.offset..self.offset + s.len()].copy_from_slice(s.as_bytes());
            self.offset += s.len();
            Ok(())
        }
    }
}

struct BoxStrErr {
    err: Box<str>,
}

impl Debug for BoxStrErr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut d = f.debug_tuple("BoxStrErr");
        d.field(&self.err);
        d.finish()
    }
}

fn main() {
    let mut raw = [0u8; 64];
    let mut writer = StackBuf::new(&mut raw);
    fmt::Write::write_fmt(&mut writer, format_args!("val={} hex={:x}", 42u32, 0xabu32)).unwrap();
    assert_eq!(writer.as_str(), "val=42 hex=ab");

    let e = BoxStrErr {
        err: String::from("boom").into_boxed_str(),
    };
    let edbg = format!("{e:?}");
    assert!(edbg.contains("BoxStrErr"));
    assert!(edbg.contains("boom"));

    let mut m: BTreeMap<u32, u32> = BTreeMap::new();
    m.insert(1, 10);
    m.insert(2, 20);
    m.insert(3, 30);
    let mut it = m.clone().into_iter();
    assert_eq!(it.len(), 3);
    let sh = it.size_hint();
    assert_eq!(sh.0, 3);
    assert_eq!(sh.1.unwrap(), 3);
    let _it_dbg = format!("{it:?}");
    let first = it.next().unwrap();
    assert_eq!(first.0, 1);
    assert_eq!(first.1, 10);
    assert_eq!(it.len(), 2);
    let iv = m.into_values();
    assert_eq!(iv.len(), 3);
    let _iv_dbg = format!("{iv:?}");

    let data = [1u8, 2, 3, 4, 5, 6, 7];
    let (chunks, rem) = data.as_chunks::<3>();
    assert_eq!(chunks.len(), 2);
    assert!(chunks[0][0] == 1 && chunks[0][1] == 2 && chunks[0][2] == 3);
    assert!(chunks[1][0] == 4 && chunks[1][1] == 5 && chunks[1][2] == 6);
    assert!(rem.len() == 1 && rem[0] == 7);

    let mut mdata = [10u8, 20, 30, 40, 50];
    let (mchunks, mrem) = mdata.as_chunks_mut::<2>();
    assert_eq!(mchunks.len(), 2);
    mchunks[1][0] = 99;
    assert!(mrem.len() == 1 && mrem[0] == 50);
    assert_eq!(mdata[2], 99);

    assert_eq!(data.chunks(3).len(), 3);
    assert_eq!(data.chunks_exact(3).len(), 2);
    assert_eq!(data[..6].chunks(3).len(), 2);

    assert_eq!(Some(1u32).and(Some("yes")).unwrap(), "yes");
    assert!(None::<u32>.and(Some("yes")).is_none());
    assert!(Some(1u32).and(None::<&str>).is_none());

    let bx: Box<[u16]> = vec![11u16, 22, 33, 44].into_boxed_slice();
    let arr: Box<[u16; 4]> = bx.try_into().unwrap();
    assert!(arr[0] == 11 && arr[1] == 22 && arr[2] == 33 && arr[3] == 44);
    let bx2: Box<[u16]> = vec![1u16, 2].into_boxed_slice();
    let err: Result<Box<[u16; 4]>, Box<[u16]>> = bx2.try_into();
    assert!(err.is_err());

    println!("c54-stdlib-collections-fmt-ok");
}
