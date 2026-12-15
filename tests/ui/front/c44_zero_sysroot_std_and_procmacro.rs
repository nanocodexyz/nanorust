// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/libcrate/src" "%t/bincrate/src" "%t/home" "%t/standalone"
// RUN: printf 'unsafe extern "C" { fn __nanorust_write_stdout(ptr: *const u8, len: usize) -> isize; fn __nanorust_panic_abort() -> !; }\npub fn check_standalone(x: u32, y: u32) -> u32 {\n    assert!(x > 0);\n    assert_eq!(x, y,);\n    assert_ne!(x, 0,);\n    if x == 99 { panic!("boom"); }\n    let base: u32 = cfg_if! { if #[cfg(unix)] { let a = x; a + y } else { 0 } };\n    base\n}\n' > "%t/standalone/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); nf="$bd/nanorust-front"; env NANORUST_MAX_THREADS=1 "$nf" compile-crate "$2/standalone/lib.rs" --crate c44_standalone --no-sysroot --edition 2024 --emit-ir "$2/standalone/t1.ir"; env NANORUST_MAX_THREADS=4 "$nf" compile-crate "$2/standalone/lib.rs" --crate c44_standalone --no-sysroot --edition 2024 --emit-ir "$2/standalone/t4.ir"; cmp "$2/standalone/t1.ir" "$2/standalone/t4.ir"; grep -q "__nanorust_write_stdout" "$2/standalone/t1.ir"; grep -q "__nanorust_panic_abort" "$2/standalone/t1.ir"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "seed_c44_std"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c44_std_lib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/libcrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/libcrate/src/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); for n in 1 4; do env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS="$n" CARGO_TARGET_DIR="$2/t$n" NANORUST_STORE="$2/s$n" "$1" build --lib --manifest-path "$2/libcrate/Cargo.toml"; done; r1=$(find "$2/t1/debug" -name "libc44_std_lib*.rlib" | head -n 1); r4=$(find "$2/t4/debug" -name "libc44_std_lib*.rlib" | head -n 1); test -n "$r1" && test -n "$r4"; cmp "$r1" "$r4"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c44_std_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/bincrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/bincrate/src/main.rs"
// RUN: printf '\nfn main() { verify_all(); }\n' >> "%t/bincrate/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=4 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/bincrate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c44_std_bin" | FileCheck "%s"
// CHECK: c44-zero-sysroot-std-and-procmacro-ok

use std::cell::RefCell;
use std::collections::VecDeque;
use std::env;
use std::fmt::Write as FmtWrite;
use std::fs;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{self, PathBuf};
use std::sync::{Arc, mpsc};
use std::time::Duration;

#[serde(rename_all = "camelCase")]
#[cfg_attr(unix, derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct Wrap<T>(pub T);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct EmptyBrace {}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub enum Msg<T> {
    #[default]
    Empty,
    BlankBrace {},
    One(T),
    Tagged {
        tag: u32,
        val: T,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Code {
    High = 10,
    Low = 2,
    Next,
}

cfg_if! {
    if #[cfg(unix)] {
        pub const CFG_IF_ITEM_VAL: u32 = 42;
    } else {
        pub const CFG_IF_ITEM_VAL: u32 = 0;
    }
}

pub struct SmallRange {
    cur: u32,
    end: u32,
}

impl Iterator for SmallRange {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        if self.cur < self.end {
            let v = self.cur;
            self.cur += 1;
            Some(v)
        } else {
            None
        }
    }
}

pub struct SmallList(u32, u32);

impl IntoIterator for SmallList {
    type Item = u32;
    type IntoIter = SmallRange;
    fn into_iter(self) -> SmallRange {
        SmallRange { cur: self.0, end: self.1 }
    }
}

fn hash_of<T: Hash>(v: &T) -> u64 {
    let mut h = DefaultHasher::new();
    v.hash(&mut h);
    h.finish()
}

#[tracing::instrument]
pub fn verify_all() {
    let w1 = Wrap(String::from("ok"));
    let w2 = w1.clone();
    assert_eq!(w1, w2);
    assert_eq!(format!("{:?}", w1), "Wrap(\"ok\")");

    assert_eq!(EmptyBrace {}, EmptyBrace {});
    assert_eq!(format!("{:?}", EmptyBrace {}), "EmptyBrace");

    let m0: Msg<u32> = Msg::default();
    let me: Msg<u32> = Msg::Empty;
    assert_eq!(m0, me);
    let mt = Msg::Tagged { tag: 3, val: 99u32 };
    assert_eq!(mt, mt.clone());
    assert_eq!(hash_of(&mt), hash_of(&mt.clone()));
    assert_eq!(format!("{:?}", mt), "Tagged { tag: 3, val: 99 }");
    let mb: Msg<u32> = Msg::BlankBrace {};
    assert_eq!(format!("{:?}", mb), "BlankBrace");
    assert!(me < Msg::One(1));

    assert!(Code::Low < Code::Next);
    assert!(Code::Next < Code::High);

    assert_eq!(CFG_IF_ITEM_VAL, 42);
    let expr_val: u32 = cfg_if! {
        if #[cfg(unix)] {
            let a = 20u32;
            a + 22
        } else {
            0u32
        }
    };
    assert_eq!(expr_val, 42);
    assert!(matches!(mt, Msg::Tagged { tag: 3, .. },));

    let mut s = String::new();
    write!(&mut s, concat!("v=", "{}"), 123,).unwrap();
    writeln!(&mut s, concat!(" ", "{}"), "end",).unwrap();
    assert_eq!(s, "v=123 end\n");
    let fa = format!("{}", format_args!(concat!("a=", "{}"), 9,));
    assert_eq!(fa, "a=9");

    let mut vd: VecDeque<u32> = VecDeque::default();
    vd.push_back(10);
    vd.push_back(20);
    let vd2 = vd.clone();
    assert_eq!(vd2.len(), 2);

    let vs = vec![String::from("alpha"), String::from("beta")];
    assert!(vs == ["alpha", "beta"]);

    let mut extended = vec![1u32];
    extended.extend(SmallList(2, 5));
    assert_eq!(extended, vec![1, 2, 3, 4]);

    let rc = RefCell::new(vec![10u32, 20]);
    rc.borrow_mut().push(30);
    assert_eq!(rc.borrow().len(), 3);

    let a = Arc::new(vec![1u32, 2, 3]);
    let a2 = Arc::clone(&a);
    assert_eq!(a2.len(), 3);

    let joined = env::join_paths(vec![PathBuf::from("/usr/bin"), PathBuf::from("/bin")]).unwrap();
    let mut split = Vec::new();
    for p in env::split_paths(&joined) {
        split.push(p.to_string_lossy().into_owned());
    }
    assert_eq!(split, vec!["/usr/bin", "/bin"]);

    let abs = path::absolute("rel_c44").unwrap();
    assert!(abs.is_absolute());
    let meta = fs::symlink_metadata("/tmp").unwrap();
    assert!(meta.file_type().is_dir());

    let (tx, rx) = mpsc::channel::<u32>();
    assert!(rx.recv_timeout(Duration::from_millis(1)).is_err());
    tx.send(77).unwrap();
    assert_eq!(rx.recv_timeout(Duration::from_millis(50)).unwrap(), 77);

    println!("c44-zero-sysroot-std-and-procmacro-ok");
}
