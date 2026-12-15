// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c30_cold_front_jit_link_stdlib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c30_cold_front_jit_link_stdlib"

use std::any::Any;
use std::cell::Cell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::ffi::{CStr, CString, OsString};
use std::path::Path;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Once, OnceLock};

static DROPS: AtomicUsize = AtomicUsize::new(0);

#[derive(PartialEq, Eq)]
struct Tracked(u32);

impl Drop for Tracked {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::Relaxed);
    }
}

struct ZstGuard;

impl Drop for ZstGuard {
    fn drop(&mut self) {
        DROPS.fetch_add(10, Ordering::Relaxed);
    }
}

fn test_arc_rc_and_zst_drop() {
    DROPS.store(0, Ordering::Relaxed);
    {
        let _g = ZstGuard;
    }
    assert_eq!(DROPS.load(Ordering::Relaxed), 10);

    DROPS.store(0, Ordering::Relaxed);
    {
        let a = Arc::new(Tracked(7));
        assert_eq!(Arc::strong_count(&a), 1);
        assert_eq!(a.0, 7);
        let b = Arc::clone(&a);
        assert!(Arc::ptr_eq(&a, &b));
        assert_eq!(Arc::strong_count(&a), 2);
        drop(a);
        assert_eq!(DROPS.load(Ordering::Relaxed), 0);
        assert_eq!(b.0, 7);
    }
    assert_eq!(DROPS.load(Ordering::Relaxed), 1);

    DROPS.store(0, Ordering::Relaxed);
    {
        let v = vec![Tracked(1), Tracked(2), Tracked(3)];
        let s: Arc<[Tracked]> = Arc::from(v);
        assert_eq!(s.len(), 3);
        assert_eq!(s[0].0, 1);
        assert_eq!(s[2].0, 3);
        let s2 = Arc::clone(&s);
        assert_eq!(Arc::strong_count(&s2), 2);
        drop(s);
        assert_eq!(DROPS.load(Ordering::Relaxed), 0);
        let empty: Arc<[Tracked]> = Arc::from([]);
        assert_eq!(empty.len(), 0);
    }
    assert_eq!(DROPS.load(Ordering::Relaxed), 3);

    let from_sl: Arc<[u32]> = Arc::from(&[10u32, 20, 30][..]);
    assert_eq!(from_sl.len(), 3);
    assert_eq!(from_sl[1], 20);

    DROPS.store(0, Ordering::Relaxed);
    {
        let r = Rc::new(Tracked(42));
        let r2 = Rc::clone(&r);
        assert_eq!(Rc::strong_count(&r), 2);
        assert!(Rc::ptr_eq(&r, &r2));
        assert_eq!(r2.0, 42);
        drop(r);
        assert_eq!(DROPS.load(Ordering::Relaxed), 0);
    }
    assert_eq!(DROPS.load(Ordering::Relaxed), 1);

    let rsl: Rc<[u16]> = Rc::from(vec![4u16, 5, 6]);
    let rsl2 = rsl.clone();
    assert_eq!(rsl2.len(), 3);
    assert_eq!(rsl2[2], 6);
}

fn test_slice_vec_box_cell_ptr_result() {
    let mut bytes = [1u8, 2, 3, 4, 5, 6];
    let (l, r) = bytes.split_at_mut(2);
    l[0] = 10;
    r[3] = 60;
    assert_eq!(bytes[0], 10);
    assert_eq!(bytes[5], 60);

    let data: &[u8] = b"hello world!";
    assert!(data.strip_prefix(b"hello ").unwrap() == &b"world!"[..]);
    assert!(data.strip_prefix(b"xyz").is_none());
    assert!(data.strip_suffix(b"!").unwrap() == &b"hello world"[..]);
    assert!(data.strip_suffix(b"?").is_none());

    let pairs: &[[u8; 2]] = &[[1, 2], [3, 4], [5, 6]];
    let flat = pairs.as_flattened();
    assert_eq!(flat.len(), 6);
    assert_eq!(flat[0], 1);
    assert_eq!(flat[5], 6);

    let arr4: [u8; 4] = (&data[0..4]).try_into().unwrap();
    assert!(arr4[0] == b'h' && arr4[1] == b'e' && arr4[2] == b'l' && arr4[3] == b'l');
    let bad: Result<[u8; 4], _> = (&data[0..3]).try_into();
    assert!(bad.is_err());

    let empty_mut: &mut [u32] = Default::default();
    assert_eq!(empty_mut.len(), 0);

    let sorted: &[&[u8]] = &[b"alpha", b"beta", b"gamma"];
    assert!(matches!(sorted.binary_search(&(&b"beta"[..])), Ok(1)));
    assert!(matches!(sorted.binary_search(&(&b"delta"[..])), Err(2)));

    let v = vec![10u8, 20, 30, 40];
    let bslice: Box<[u8]> = v.into_boxed_slice();
    assert_eq!(bslice.len(), 4);
    assert_eq!(bslice[3], 40);

    let mut v2 = Vec::with_capacity(4);
    v2.push(7u32);
    v2.push(8u32);
    let ptr = v2.as_mut_ptr();
    let len = v2.len();
    let cap = v2.capacity();
    std::mem::forget(v2);
    let rebuilt = unsafe { Vec::from_raw_parts(ptr, len, cap) };
    assert_eq!(rebuilt.len(), 2);
    assert_eq!(rebuilt[0], 7);
    assert_eq!(rebuilt[1], 8);

    let boxed = Box::new(99u64);
    let raw = Box::into_raw(boxed);
    let unboxed = unsafe { Box::from_raw(raw) };
    assert_eq!(*unboxed, 99);

    let c = Cell::new(10i32);
    assert_eq!(c.replace(25), 10);
    assert_eq!(c.get(), 25);

    DROPS.store(0, Ordering::Relaxed);
    {
        let oc = Cell::new(Some(Tracked(1)));
        oc.set(Some(Tracked(2)));
        assert_eq!(DROPS.load(Ordering::Relaxed), 1);
        let taken = oc.take();
        assert_eq!(taken.unwrap().0, 2);
        assert_eq!(DROPS.load(Ordering::Relaxed), 2);
        assert!(oc.take().is_none());
    }

    let mut slot = [0u8; 8];
    unsafe {
        std::ptr::write_bytes(slot.as_mut_ptr(), 0x5a, 4);
        slot.as_mut_ptr().add(4).write_volatile(0xaa);
    }
    assert_eq!(slot[0], 0x5a);
    assert_eq!(slot[3], 0x5a);
    assert_eq!(slot[4], 0xaa);
    let rptr = std::ptr::from_ref(&slot[4]);
    assert_eq!(unsafe { *rptr }, 0xaa);

    let r1: Result<u16, u16> = Ok(5);
    let r2: Result<u16, u16> = Ok(5);
    let r3: Result<u16, u16> = Err(5);
    assert!(r1 == r2);
    assert!(r1 != r3);
}

fn test_iter_str_collections_sync_any_fs() {
    let parts: Vec<&str> = "a:b:c:d".splitn(3, ':').collect();
    assert_eq!(parts.len(), 3);
    assert!(parts[0] == "a");
    assert!(parts[1] == "b");
    assert!(parts[2] == "c:d");

    let cparts: Vec<&str> = "one,two;three".split(|c: char| c == ',' || c == ';').collect();
    assert_eq!(cparts.len(), 3);
    assert!(cparts[1] == "two");

    let stepped: Vec<usize> = (0usize..10).step_by(3).collect();
    assert_eq!(stepped.len(), 4); assert_eq!(stepped[0], 0); assert_eq!(stepped[1], 3); assert_eq!(stepped[2], 6); assert_eq!(stepped[3], 9);

    assert!(matches!([1u32, 2, 3].iter().cmp([1u32, 2, 4].iter()), std::cmp::Ordering::Less));
    assert!(matches!([1u32, 2].iter().cmp([1u32, 2].iter()), std::cmp::Ordering::Equal));

    let mut pk = [2u32, 4, 5].into_iter().peekable();
    assert!(matches!(pk.next_if(|&x| x % 2 == 0), Some(2)));
    assert!(pk.next_if(|&x| x == 99).is_none());
    assert!(matches!(pk.next_if(|&x| x == 4), Some(4)));
    assert!(matches!(pk.next(), Some(5)));

    let cs = CString::new("hello").unwrap();
    let back = unsafe { CStr::from_ptr(cs.as_ptr()) };
    assert!(back.to_bytes() == &b"hello"[..]);
    assert!(CString::new("ab\0cd").is_err());

    #[derive(Default)]
    struct SimpleHasher(u64);
    impl std::hash::Hasher for SimpleHasher {
        fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.0 = self.0.wrapping_mul(0x100000001b3) ^ u64::from(b);
            }
        }
        fn finish(&self) -> u64 {
            self.0
        }
    }
    type FastBuild = std::hash::BuildHasherDefault<SimpleHasher>;

    let mut hm: HashMap<u32, u32, FastBuild> = HashMap::default();
    hm.insert(1, 10);
    hm.insert(2, 20);
    assert_eq!(hm[&1], 10);
    assert_eq!(*hm.entry(3).or_insert_with(|| 30), 30);
    let mut sum = 0u32;
    for (&k, &v) in &hm {
        sum += k + v;
    }
    assert_eq!(sum, 66);

    let mut hs: HashSet<u32, FastBuild> = HashSet::default();
    hs.reserve(8);
    hs.extend([1u32, 2, 3, 2]);
    assert_eq!(hs.len(), 3);
    assert!(hs.contains(&2));

    let mut bt: BTreeMap<String, usize> = BTreeMap::new();
    bt.insert(String::from("a"), 1);
    bt.insert(String::from("b"), 2);
    bt.insert(String::from("c"), 3);
    bt.retain(|_, v| *v != 2);
    assert_eq!(bt.len(), 2);
    assert!(matches!(bt.get("a").copied(), Some(1)));
    assert!(bt.get("b").is_none());
    assert!(matches!(bt.get("c").copied(), Some(3)));

    let mut dq = VecDeque::from([10u32, 15, 20, 25]);
    dq.retain(|&x| x % 10 == 0);
    assert_eq!(dq.len(), 2);
    assert_eq!(dq[0], 10);
    assert_eq!(dq[1], 20);

    static ONCE: Once = Once::new();
    static ONCE_COUNT: AtomicUsize = AtomicUsize::new(0);
    ONCE.call_once(|| {
        ONCE_COUNT.fetch_add(1, Ordering::Relaxed);
    });
    ONCE.call_once(|| {
        ONCE_COUNT.fetch_add(1, Ordering::Relaxed);
    });
    assert_eq!(ONCE_COUNT.load(Ordering::Relaxed), 1);

    let mut ol: OnceLock<String> = OnceLock::new();
    let _ = ol.set(String::from("cached"));
    assert!(ol.take().unwrap() == "cached");
    assert!(ol.take().is_none());

    thread_local! {
        static TL: Cell<u32> = const { Cell::new(77) };
    }
    let tl_v = TL.try_with(|c| c.get()).unwrap();
    assert_eq!(tl_v, 77);

    let payload = String::from("boom");
    let any_ref: &(dyn Any + Send) = &payload;
    assert!(any_ref.downcast_ref::<u32>().is_none());
    assert!(any_ref.downcast_ref::<String>().unwrap() == "boom");

    let io_err = std::io::Error::other("custom");
    assert!(matches!(io_err.kind(), std::io::ErrorKind::Other));

    let dir = Path::new("/tmp/nr_c30_stdlib_test");
    std::fs::create_dir_all(dir).unwrap();
    let f1 = dir.join("a.txt");
    let f2 = f1.with_extension("bak");
    let mut os = OsString::new();
    os.push("x");
    os.push("_y");
    assert!(os.to_str().unwrap() == "x_y");
    std::fs::write(&f1, "hello-c30").unwrap();
    assert!(std::fs::read_to_string(&f1).unwrap() == "hello-c30");
    assert!(std::fs::read(&f1).unwrap().as_slice() == &b"hello-c30"[..]);
    assert!(std::fs::metadata(&f1).is_ok());
    std::fs::rename(&f1, &f2).unwrap();
    assert!(std::fs::read_to_string(&f2).unwrap() == "hello-c30");
    std::fs::remove_file(&f2).unwrap();
    assert!(std::env::var("NR_C30_NONEXISTENT_VAR_99999").is_err());
}

fn main() {
    test_arc_rc_and_zst_drop();
    test_slice_vec_box_cell_ptr_result();
    test_iter_str_collections_sync_any_fs();
    println!("c30-jit-link-stdlib-ok");
}
