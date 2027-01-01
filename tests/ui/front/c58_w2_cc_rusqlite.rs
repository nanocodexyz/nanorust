// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="c58_w2_cc_rusqlite"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: sh -c 'set -eu; cd "$2"; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_REMOTE=off NANORUST_LD_STRICT=1 NANORUST_STORE="$2/store" "$1" build -j 1' _ "%nanorust" "%t.dir"
// RUN: "%t.dir/target/debug/c58_w2_cc_rusqlite" | %FileCheck "%s"
// CHECK: c58-w2-cc-rusqlite-ok

use std::borrow::{Borrow, BorrowMut};
use std::ffi::{OsStr, OsString};
use std::hash::Hasher;
use std::path::{Path, PathBuf};

struct Count(u64);

impl Hasher for Count {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        self.0 = bytes.len() as u64;
    }
    fn write_u16(&mut self, word: u16) {
        self.0 = word as u64;
    }
}

fn take_pair(iter: &mut dyn Iterator<Item = (u32, u64)>) -> (u32, u64) {
    iter.next().unwrap()
}

fn identity<T: Borrow<Q>, Q: ?Sized>(value: &T) -> &Q {
    value.borrow()
}

fn identity_mut<T: BorrowMut<Q>, Q: ?Sized>(value: &mut T) -> &mut Q {
    value.borrow_mut()
}

trait TypeInfo: Sized {
    const EMPTY: bool = std::mem::size_of::<Self>() == 0;
    const DROPS: bool = std::mem::needs_drop::<Self>();
}

impl<T> TypeInfo for T {}

fn properties<T>() -> (bool, bool) {
    (T::EMPTY, T::DROPS)
}

struct IntoIter<K, V>(Option<(K, V)>);

impl<K, V> Iterator for IntoIter<K, V> {
    type Item = (K, V);

    fn next(&mut self) -> Option<Self::Item> {
        self.0.take()
    }
}

fn key<K, V>(mut iter: IntoIter<K, V>) -> Option<K> {
    iter.next().map(|(k, _)| k)
}

trait Feed {
    type Item;
    fn next(&mut self) -> Result<Option<Self::Item>, ()>;
}

struct Wrapped<F>(F);

impl<F, O> Feed for Wrapped<F>
where
    F: FnMut() -> Result<Option<O>, ()>,
{
    type Item = O;
    fn next(&mut self) -> Result<Option<O>, ()> {
        (self.0)()
    }
}

trait Source {
    type Value;
    fn filter_map<F, O>(&mut self, f: F) -> Wrapped<F>
    where
        F: FnMut() -> Result<Option<O>, ()>,
    {
        Wrapped(f)
    }

    fn read<F, O>(&mut self, f: F) -> Result<Option<O>, ()>
    where
        F: FnMut() -> Result<Option<O>, ()>,
    {
        self.filter_map(f).next()
    }
}

struct Input;

impl Source for Input {
    type Value = u16;
}

const fn table() -> &'static [u8; 8] {
    #[repr(C)]
    struct Aligned {
        align: [u64; 0],
        bytes: [u8; 8],
    }
    const DATA: Aligned = Aligned { align: [], bytes: [73; 8] };
    &DATA.bytes
}

fn main() {
    let layout = unsafe { std::alloc::Layout::from_size_align_unchecked(13, 4) };
    assert_eq!(layout.size(), 13);
    assert_eq!(layout.align(), 4);
    let data = table();
    assert_eq!(data[7], 73);
    assert_eq!(data.as_ptr() as usize % 8, 0);
    let mut h = Count(0);
    h.write_i16(-2);
    assert_eq!(h.finish(), 65534);
    assert_eq!(key(IntoIter(Some((8u32, 1u8)))), Some(8));
    assert_eq!(Input.read(|| Ok(Some(9u32))).unwrap(), Some(9));
    assert_eq!(properties::<()>(), (true, false));
    assert_eq!(properties::<String>(), (false, true));
    let nz = std::num::NonZeroU32::new(32).unwrap();
    assert_eq!(nz.leading_zeros(), 26);
    assert_eq!(nz.trailing_zeros(), 5);
    let mut data = [1u32, 2, 3, 4];
    let mut other = [7u32, 8];
    unsafe {
        let p = data.as_mut_ptr();
        p.copy_to(p.add(1), 3);
        std::ptr::swap_nonoverlapping(p, other.as_mut_ptr(), 2);
        p.copy_to_nonoverlapping(p.add(2), 2);
    }
    assert_eq!(data, [7, 8, 7, 8]);
    assert_eq!(other, [1, 1]);
    let pairs = [(17u8, 23u16)];
    let (a, b) = take_pair(&mut pairs.into_iter().map(|(k, v)| (k.into(), v.into())));
    assert_eq!(a, 17);
    assert_eq!(b, 23);
    let mut word = "first";
    let r: &&str = identity(&word);
    assert_eq!(*r, "first");
    let s: &str = identity(&word);
    assert_eq!(s, "first");
    let slot: &mut &str = identity_mut(&mut word);
    *slot = "second";
    assert_eq!(word, "second");
    let absolute: Box<Path> = PathBuf::from("/tmp").into();
    assert!(absolute.is_absolute());
    assert!(absolute.has_root());
    assert!(!absolute.is_relative());
    let relative = PathBuf::from("a/b").into_boxed_path();
    assert!(relative.is_relative());
    assert!(!relative.has_root());
    assert_eq!(relative.to_str().unwrap(), "a/b");
    let empty = Box::<Path>::from(PathBuf::new());
    assert!(empty.is_relative());
    assert!(!empty.is_absolute());
    let os: Box<OsStr> = OsString::from("xyz").into_boxed_os_str();
    assert_eq!(os.to_str().unwrap(), "xyz");
    println!("c58-w2-cc-rusqlite-ok");
}
