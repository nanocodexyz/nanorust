// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/libcrate/src" "%t/bincrate/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c40"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c40_det_lib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/libcrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/libcrate/src/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); for n in 1 2 4 16; do env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS="$n" CARGO_TARGET_DIR="$2/t$n" NANORUST_STORE="$2/s$n" "$1" build --lib --manifest-path "$2/libcrate/Cargo.toml"; done; r1=$(find "$2/t1/debug" -name "libc40_det_lib*.rlib" | head -n 1); r2=$(find "$2/t2/debug" -name "libc40_det_lib*.rlib" | head -n 1); r4=$(find "$2/t4/debug" -name "libc40_det_lib*.rlib" | head -n 1); r16=$(find "$2/t16/debug" -name "libc40_det_lib*.rlib" | head -n 1); test -n "$r1" && test -n "$r2" && test -n "$r4" && test -n "$r16"; cmp "$r1" "$r2"; cmp "$r1" "$r4"; cmp "$r1" "$r16"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c40_run_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/bincrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/bincrate/src/main.rs"
// RUN: printf '\nfn main() { verify_all(); }\n' >> "%t/bincrate/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=4 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/bincrate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c40_run_bin"

use core::cell::Cell;
use core::fmt::{self, Debug};
use core::mem::MaybeUninit;
use core::{slice, str};
use std::borrow::Cow;
use std::u8;

const LABEL_OK: &str = "ok";

pub mod sealed {
    use core::mem::MaybeUninit;

    pub trait Sealed {
        type Buffer;
        fn write_into(self, buf: &mut Self::Buffer) -> &str;
    }
}

pub trait IntLike: sealed::Sealed {
    const MAX_LEN: usize;
}

impl IntLike for u64 {
    const MAX_LEN: usize = 20;
}

impl IntLike for i128 {
    const MAX_LEN: usize = 40;
}

impl sealed::Sealed for u64 {
    type Buffer = [MaybeUninit<u8>; 20];

    fn write_into(self, buf: &mut Self::Buffer) -> &str {
        let mut n = self;
        let mut i = u64::MAX_LEN;
        let ptr = buf.as_mut_ptr() as *mut u8;
        if n == 0 {
            i -= 1;
            unsafe {
                *ptr.add(i) = b'0';
            }
        } else {
            while n > 0 {
                i -= 1;
                let digit = (n % 10) as u8;
                n /= 10;
                unsafe {
                    *ptr.add(i) = b'0' + digit;
                }
            }
        }
        let len = u64::MAX_LEN - i;
        unsafe { str::from_utf8_unchecked(slice::from_raw_parts(ptr.add(i), len)) }
    }
}

pub struct Buffer {
    bytes: [MaybeUninit<u8>; i128::MAX_LEN],
}

impl Buffer {
    pub fn new() -> Self {
        Self {
            bytes: [MaybeUninit::<u8>::uninit(); i128::MAX_LEN],
        }
    }

    pub fn format_val<I: IntLike>(&mut self, val: I) -> &str {
        let out = val.write_into(unsafe {
            &mut *(&mut self.bytes as *mut [MaybeUninit<u8>; i128::MAX_LEN]
                as *mut <I as sealed::Sealed>::Buffer)
        });
        assert!(out.len() <= I::MAX_LEN);
        out
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct CfgEntry {
    pub id: u64,
    #[cfg(unix)]
    pub unix_ino: u64,
    #[cfg(windows)]
    pub win_handle: u64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CfgState {
    Active(u32),
    #[cfg(windows)]
    WinOnly(u16),
    Done,
}

pub fn make_cfg_entry(id: u64) -> CfgEntry {
    CfgEntry {
        id,
        #[cfg(unix)]
        unix_ino: id * 7,
        #[cfg(windows)]
        win_handle: 0,
    }
}

pub fn match_cfg_state(s: CfgState) -> u32 {
    match s {
        CfgState::Active(v) => v + 1,
        #[cfg(windows)]
        CfgState::WinOnly(w) => w as u32,
        CfgState::Done => 0,
    }
}

fn is_upper_byte(b: &u8) -> bool {
    *b >= b'A' && *b <= b'Z'
}

pub fn check_option_map_or(opt: Option<&u8>) -> bool {
    opt.map_or(false, is_upper_byte)
}

pub fn check_option_map_or_else(opt: Option<u32>) -> u32 {
    opt.map_or_else(|| 99, |x| x * 3)
}

pub fn check_maybe_uninit(seed: u64) -> u64 {
    let mut slot = MaybeUninit::<u64>::uninit();
    slot.write(seed + 10);
    let p = slot.as_ptr();
    let v1 = unsafe { *p };
    let v2 = *unsafe { slot.assume_init_ref() };
    let v3 = unsafe { slot.assume_init() };
    v1 + v2 + v3
}

pub fn check_ascii_and_radix(ch: char, hex: &str) -> (bool, u8) {
    let ok = ch.is_ascii() && b'Z'.is_ascii();
    let parsed = u8::from_str_radix(hex, 16).unwrap_or(0);
    (ok, parsed)
}

pub fn check_cow_into_owned(borrowed: bool) -> String {
    let c: Cow<'_, str> = if borrowed {
        Cow::Borrowed("hello-cold-front")
    } else {
        Cow::Owned("owned-cold-front".to_string())
    };
    c.into_owned()
}

pub struct DebugProbe {
    byte: u8,
    flag: bool,
    cell: Cell<u32>,
}

impl Debug for DebugProbe {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DebugProbe")
            .field("byte", &self.byte)
            .field("flag", &self.flag)
            .field("cell", &self.cell)
            .finish()
    }
}

pub fn fmt_probe() -> String {
    let p = DebugProbe {
        byte: 42,
        flag: true,
        cell: Cell::new(7),
    };
    format!("{:?}", p)
}

pub fn verify_all() {
    assert_eq!(LABEL_OK, "ok");

    let mut buf = Buffer::new();
    assert_eq!(buf.format_val(0u64), "0");
    assert_eq!(buf.format_val(123456789u64), "123456789");

    let e = make_cfg_entry(5);
    assert_eq!(e.id, 5);
    #[cfg(unix)]
    assert_eq!(e.unix_ino, 35);
    assert_eq!(match_cfg_state(CfgState::Active(11)), 12);
    assert_eq!(match_cfg_state(CfgState::Done), 0);

    let b_up = b'Q';
    let b_lo = b'q';
    assert!(check_option_map_or(Some(&b_up)));
    assert!(!check_option_map_or(Some(&b_lo)));
    assert!(!check_option_map_or(None));
    assert_eq!(check_option_map_or_else(Some(7)), 21);
    assert_eq!(check_option_map_or_else(None), 99);

    assert_eq!(check_maybe_uninit(32), 126);

    let (ok1, v1) = check_ascii_and_radix('A', "2a");
    assert!(ok1);
    assert_eq!(v1, 42);
    let (ok2, v2) = check_ascii_and_radix('λ', "ff");
    assert!(!ok2);
    assert_eq!(v2, 255);

    assert_eq!(check_cow_into_owned(true), "hello-cold-front");
    assert_eq!(check_cow_into_owned(false), "owned-cold-front");

    let dbg = fmt_probe();
    assert!(dbg.contains("42"), "missing u8 debug: {dbg}");
    assert!(dbg.contains("true"), "missing bool debug: {dbg}");
    assert!(dbg.contains("Cell { value: 7 }"), "missing Cell debug: {dbg}");

    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        use std::os::unix::io::{FromRawFd, IntoRawFd};
        let meta = std::fs::metadata("/dev/null").unwrap();
        let _dev: u64 = meta.dev();
        let f = std::fs::File::open("/dev/null").unwrap();
        let raw = f.into_raw_fd();
        assert!(raw >= 0);
        let f2 = unsafe { std::fs::File::from_raw_fd(raw) };
        drop(f2);
    }
}
