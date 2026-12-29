// RUN: rm -rf "%t" && mkdir -p "%t/dep/src" "%t/app/src"
// RUN: printf '[package]\nname = "w4_sync_dep"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/dep/Cargo.toml"
// RUN: sed -n 's|^//DEP: ||p; s|^//DEP:$||p' "%s" > "%t/dep/src/lib.rs"
// RUN: printf '[package]\nname = "c55_w4_ncbuild_nanocloud_bin"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nw4_sync_dep = { path = "../dep" }\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; front="$(dirname "$1")/nanorust-front"; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off NANORUST_MAX_THREADS=1 "$front" compile-crate "$2/dep/src/lib.rs" --crate w4_sync_dep --edition 2024 --emit-nrx "$2/dep.nrx" --strict && env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off NANORUST_MAX_THREADS=1 "$front" compile-crate "$2/app/src/main.rs" --crate c55_w4_app --edition 2024 --extern "w4_sync_dep=$2/dep.nrx" --strict' _ "%nanorust" "%t"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c55_w4_ncbuild_nanocloud_bin" | FileCheck "%s"
// CHECK: c55-w4-ncbuild-nanocloud-ok
//DEP: use std::sync::Arc;
//DEP:
//DEP: pub fn new_arc_with<T>(make: impl FnOnce() -> T, fill: impl FnOnce(&mut T)) -> Arc<T> {
//DEP:     let mut val = make();
//DEP:     fill(&mut val);
//DEP:     Arc::new(val)
//DEP: }
//DEP:
//DEP: pub trait NamedMachine: Copy {
//DEP:     const NAME: &'static str;
//DEP:     fn code(self) -> u32;
//DEP: }
//DEP:
//DEP: pub struct SmallBag<T> {
//DEP:     items: Vec<T>,
//DEP: }
//DEP:
//DEP: impl<T> SmallBag<T> {
//DEP:     pub fn new(items: Vec<T>) -> Self {
//DEP:         Self { items }
//DEP:     }
//DEP: }
//DEP:
//DEP: pub struct SmallBagIntoIter<T> {
//DEP:     inner: std::vec::IntoIter<T>,
//DEP: }
//DEP:
//DEP: impl<T> Iterator for SmallBagIntoIter<T> {
//DEP:     type Item = T;
//DEP:     fn next(&mut self) -> Option<T> {
//DEP:         self.inner.next()
//DEP:     }
//DEP: }
//DEP:
//DEP: impl<T> IntoIterator for SmallBag<T> {
//DEP:     type Item = T;
//DEP:     type IntoIter = SmallBagIntoIter<T>;
//DEP:     fn into_iter(self) -> Self::IntoIter {
//DEP:         SmallBagIntoIter {
//DEP:             inner: self.items.into_iter(),
//DEP:         }
//DEP:     }
//DEP: }
//DEP:
//DEP: pub struct PairIter<'a, K, V> {
//DEP:     slice: &'a [(K, V)],
//DEP:     idx: usize,
//DEP: }
//DEP:
//DEP: impl<'a, K, V> PairIter<'a, K, V> {
//DEP:     pub fn new(slice: &'a [(K, V)]) -> Self {
//DEP:         Self { slice, idx: 0 }
//DEP:     }
//DEP: }
//DEP:
//DEP: impl<'a, K, V> Iterator for PairIter<'a, K, V> {
//DEP:     type Item = (&'a K, &'a V);
//DEP:     fn next(&mut self) -> Option<Self::Item> {
//DEP:         if self.idx < self.slice.len() {
//DEP:             let pair = &self.slice[self.idx];
//DEP:             self.idx += 1;
//DEP:             Some((&pair.0, &pair.1))
//DEP:         } else {
//DEP:             None
//DEP:         }
//DEP:     }
//DEP: }
use std::error::Error;
use std::fmt;
use std::fs::OpenOptions;
use std::io::{BufReader, BufWriter, Cursor, Read, Seek, SeekFrom, Write};
use std::sync::{Arc, OnceLock};

struct Leaf<A> {
    slots: [Option<A>; 4],
}

impl<A> Leaf<A> {
    const fn new() -> Self {
        Self {
            slots: [const { None }; 4],
        }
    }
}

fn unique_leaf<A: Clone>(leaf: &mut Arc<Leaf<A>>, start: usize, end: usize) -> &mut Leaf<A> {
    if Arc::strong_count(leaf) > 1 {
        let shared = &**leaf;
        let copy = w4_sync_dep::new_arc_with(Leaf::new, |fresh| {
            for (slot, item) in fresh.slots[start..end].iter_mut().zip(&shared.slots[start..end]) {
                *slot = item.clone();
            }
        });
        *leaf = copy;
    }
    Arc::get_mut(leaf).expect("unique leaf")
}

fn unique_leaf_closure<A: Clone>(leaf: &mut Arc<Leaf<A>>) -> &mut Leaf<A> {
    if Arc::strong_count(leaf) > 1 {
        let shared = &**leaf;
        let copy = w4_sync_dep::new_arc_with(
            || Leaf {
                slots: [const { None }; 4],
            },
            |fresh| {
                for i in 0..4 {
                    fresh.slots[i] = shared.slots[i].clone();
                }
            },
        );
        *leaf = copy;
    }
    Arc::get_mut(leaf).expect("unique leaf closure")
}

struct CustomSeek {
    pos: u64,
    rewinds: u64,
}

impl Seek for CustomSeek {
    fn seek(&mut self, pos: SeekFrom) -> std::io::Result<u64> {
        match pos {
            SeekFrom::Start(n) => {
                self.pos = n;
                if n == 0 {
                    self.rewinds += 1;
                }
                Ok(self.pos)
            }
            SeekFrom::Current(d) => {
                self.pos = self.pos.saturating_add_signed(d);
                Ok(self.pos)
            }
            SeekFrom::End(_) => Ok(0),
        }
    }
}

fn rewind_generic<S: Seek>(s: &mut S) -> std::io::Result<()> {
    s.rewind()
}

#[derive(Clone, Copy)]
struct ToyState(u32);

impl w4_sync_dep::NamedMachine for ToyState {
    const NAME: &'static str = "toy-machine";
    fn code(self) -> u32 {
        self.0
    }
}

fn machine_label<M: w4_sync_dep::NamedMachine>(m: M) -> (&'static str, u32) {
    (M::NAME, m.code())
}

#[derive(Debug)]
struct MyErr(u32);

impl fmt::Display for MyErr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "my-err-{}", self.0)
    }
}

impl Error for MyErr {}

struct MapWrap(Vec<(String, Arc<str>)>);

impl fmt::Debug for MapWrap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(w4_sync_dep::PairIter::new(&self.0)).finish()
    }
}

fn main() {
    let mut l1 = Arc::new(Leaf {
        slots: [Some(10u32), Some(20), None, None],
    });
    let _shared = Arc::clone(&l1);
    let u = unique_leaf(&mut l1, 0, 2);
    u.slots[2] = Some(30);
    assert_eq!(l1.slots[0], Some(10));
    assert_eq!(l1.slots[2], Some(30));

    let _shared2 = Arc::clone(&l1);
    let u2 = unique_leaf_closure(&mut l1);
    u2.slots[3] = Some(40);
    assert_eq!(l1.slots[3], Some(40));

    let mut cur = Cursor::new(b"hello world".to_vec());
    let mut buf = [0u8; 5];
    assert_eq!(cur.read(&mut buf).unwrap(), 5);
    assert_eq!(&buf, b"hello");
    cur.rewind().unwrap();
    let mut buf2 = [0u8; 5];
    assert_eq!(cur.read(&mut buf2).unwrap(), 5);
    assert_eq!(&buf2, b"hello");

    let tmp_path = std::env::temp_dir().join(format!("c55_w4_rewind_{}.txt", std::process::id()));
    {
        let mut f = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(true)
            .open(&tmp_path)
            .unwrap();
        f.write_all(b"first-content").unwrap();
        f.rewind().unwrap();
        let mut s = String::new();
        f.read_to_string(&mut s).unwrap();
        assert_eq!(s, "first-content");
        f.set_len(0).unwrap();
        f.rewind().unwrap();
        f.write_all(b"rewound!").unwrap();
        f.rewind().unwrap();
        let mut s2 = String::new();
        f.read_to_string(&mut s2).unwrap();
        assert_eq!(s2, "rewound!");

        let mut bw = BufWriter::new(f);
        bw.write_all(b"tail").unwrap();
        bw.rewind().unwrap();
    }
    {
        let f_read = std::fs::File::open(&tmp_path).unwrap();
        let mut br = BufReader::new(f_read);
        let mut b2 = [0u8; 4];
        assert_eq!(br.read(&mut b2).unwrap(), 4);
        assert_eq!(&b2, b"rewo");
        br.rewind().unwrap();
        let mut all = String::new();
        br.read_to_string(&mut all).unwrap();
        assert_eq!(all, "rewound!tail");
    }
    let _ = std::fs::remove_file(&tmp_path);

    let mut cs = CustomSeek { pos: 99, rewinds: 0 };
    rewind_generic(&mut cs).unwrap();
    assert_eq!(cs.pos, 0);
    assert_eq!(cs.rewinds, 1);

    let dbg_s = format!("\"{}\"", "a\nb\'c\"d\\e\0\t\r\x07".escape_debug());
    assert_eq!(dbg_s, "\"a\\nb\\'c\\\"d\\\\e\\0\\t\\r\\u{7}\"");
    let def_s = format!("\"{}\"", "❤\n!".escape_default());
    assert_eq!(def_s, "\"\\u{2764}\\n!\"");

    let cell: Arc<OnceLock<u32>> = Arc::new(OnceLock::default());
    assert_eq!(format!("{cell:?}"), "OnceLock(<uninit>)");
    let _ = cell.set(77);
    assert_eq!(format!("{cell:?}"), "OnceLock(77)");

    let v: Vec<u32> = vec![1, 2, 3];
    let boxed: Box<[u32]> = v.into();
    assert_eq!(&*boxed, &[1, 2, 3]);

    let a: Arc<str> = Arc::from("alpha");
    let b: Arc<str> = Arc::from("beta");
    assert!(a < b);
    assert_eq!(a.partial_cmp(&b), Some(std::cmp::Ordering::Less));

    let u_arc = Arc::new(String::from("solo"));
    assert_eq!(Arc::unwrap_or_clone(u_arc), "solo");
    let s_arc = Arc::new(String::from("shared"));
    let s_arc2 = Arc::clone(&s_arc);
    assert_eq!(Arc::unwrap_or_clone(s_arc), "shared");
    assert_eq!(&*s_arc2, "shared");

    let mut dst = vec![1u32];
    dst.extend(w4_sync_dep::SmallBag::new(vec![2, 3, 4]));
    assert_eq!(dst, vec![1, 2, 3, 4]);

    let mw = MapWrap(vec![(String::from("k"), Arc::from("v"))]);
    assert_eq!(format!("{mw:?}"), "{\"k\": \"v\"}");

    let ae = Arc::new(MyErr(9));
    assert_eq!(format!("{ae}"), "my-err-9");
    assert!(ae.source().is_none());
    let de: &dyn Error = &*ae;
    assert_eq!(de.downcast_ref::<MyErr>().map(|e| e.0), Some(9));

    assert_eq!(machine_label(ToyState(5)), ("toy-machine", 5));
    println!("c55-w4-ncbuild-nanocloud-ok");
}
