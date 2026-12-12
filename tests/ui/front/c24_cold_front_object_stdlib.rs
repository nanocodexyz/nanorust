// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c24_cold_front_object_stdlib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c24_cold_front_object_stdlib"

use core::cmp::Ordering;
use core::fmt::{self, Write};
use core::hash::{BuildHasherDefault, Hash, Hasher};
use std::borrow::Cow;
use std::collections::HashMap;
use std::collections::hash_map::Entry;

#[derive(Default)]
struct SimpleHasher(u64);

impl Hasher for SimpleHasher {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = self.0.wrapping_mul(0x100000001b3) ^ (b as u64);
        }
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Num(i32);

impl Hash for Num {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write(&self.0.to_le_bytes());
    }
}

impl fmt::Debug for Num {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Rec {
    opt: Option<usize>,
    tag: u32,
}

#[derive(Debug)]
struct DbgRec {
    opt: Option<Num>,
    tag: Num,
}

fn test_hashmap_entry_clone_eq_debug() {
    let hb: BuildHasherDefault<SimpleHasher> = BuildHasherDefault::default();
    let hb2 = hb.clone();
    let mut m: HashMap<String, i32, BuildHasherDefault<SimpleHasher>> = HashMap::with_hasher(hb2);
    m.reserve(32);

    *m.entry(String::from("alpha")).or_insert(10) += 5;
    assert_eq!(m.get("alpha"), Some(&15));

    let v = m.entry(String::from("beta")).or_default();
    assert_eq!(*v, 0);
    *v = 42;

    match m.entry(String::from("alpha")) {
        Entry::Occupied(mut occ) => {
            assert_eq!(occ.key().as_str(), "alpha");
            assert_eq!(*occ.get(), 15);
            *occ.get_mut() = 20;
            let prev = occ.insert(25);
            assert_eq!(prev, 20);
            let r = occ.into_mut();
            *r += 1;
        }
        Entry::Vacant(_) => panic!("expected occupied"),
    }
    assert_eq!(m.get("alpha"), Some(&26));

    match m.entry(String::from("gamma")) {
        Entry::Vacant(vac) => {
            assert_eq!(vac.key().as_str(), "gamma");
            let r = vac.insert(99);
            *r += 1;
        }
        Entry::Occupied(_) => panic!("expected vacant"),
    }
    assert_eq!(m.get("gamma"), Some(&100));

    let unused_key = match m.entry(String::from("delta")) {
        Entry::Vacant(vac) => vac.into_key(),
        Entry::Occupied(_) => panic!("expected vacant"),
    };
    assert_eq!(unused_key.as_str(), "delta");
    assert_eq!(m.len(), 3);

    for i in 0..40i32 {
        let mut k = String::new();
        let _ = write!(&mut k, "k{}", i);
        *m.entry(k).or_insert(0) += i;
    }
    assert_eq!(m.len(), 43);
    assert_eq!(m.get("k39"), Some(&39));

    let m2 = m.clone();
    assert!(m == m2);
    assert!(!(m != m2));
    assert_eq!(m2.get("alpha"), Some(&26));
    assert_eq!(m2.get("k39"), Some(&39));

    let mut m3 = m2.clone();
    m3.insert(String::from("alpha"), 999);
    assert!(m != m3);

    let mut tiny: HashMap<Num, Num, BuildHasherDefault<SimpleHasher>> = HashMap::with_hasher(BuildHasherDefault::default());
    tiny.insert(Num(7), Num(70));
    let mut dbg_s = String::new();
    let _ = write!(&mut dbg_s, "{:?}", tiny);
    assert_eq!(dbg_s.as_str(), "{7: 70}");
}

fn is_alnum(b: u8) -> bool {
    (b >= b'a' && b <= b'z') || (b >= b'A' && b <= b'Z') || (b >= b'0' && b <= b'9')
}

fn test_str_patterns_and_iterators() {
    let s = "__hello,world+foo,bar__";
    assert!(s.contains(','));
    assert!(!s.contains('!'));
    assert!(s.starts_with('_'));
    assert!(s.ends_with('_'));
    assert_eq!(s.strip_prefix('_'), Some("_hello,world+foo,bar__"));
    assert_eq!(s.strip_suffix('_'), Some("__hello,world+foo,bar_"));
    assert_eq!(s.trim_start_matches('_'), "hello,world+foo,bar__");
    assert_eq!(s.trim_end_matches('_'), "__hello,world+foo,bar");
    assert_eq!("ababfoo".trim_start_matches("ab"), "foo");
    assert_eq!("fooabab".trim_end_matches("ab"), "foo");

    let mut parts = "seg,sec,attr1+attr2".split(',');
    assert_eq!(parts.next(), Some("seg"));
    assert_eq!(parts.next(), Some("sec"));
    let rest = parts.next().unwrap();
    let mut toks = Vec::new();
    for tok in rest.split('+') {
        toks.push(tok);
    }
    assert_eq!(toks.len(), 2);
    assert_eq!(toks[0], "attr1");
    assert_eq!(toks[1], "attr2");
    assert_eq!(parts.next(), None);

    let clean: String = "a-b_9!".bytes().map(|b| if is_alnum(b) || b == b'_' { b as char } else { '_' }).collect();
    assert_eq!(clean.as_str(), "a_b_9_");

    let mut lines = Vec::new();
    for line in "first\r\nsecond\nthird\n".lines() {
        lines.push(line);
    }
    assert_eq!(lines.len(), 3);
    assert_eq!(lines[0], "first");
    assert_eq!(lines[1], "second");
    assert_eq!(lines[2], "third");

    let data = [1i32, 2, 3, 4, 5, 6];
    let picked: Vec<i32> = data.iter().copied().filter(|&x| x % 2 == 0).take(2).collect();
    assert_eq!(picked.len(), 2);
    assert_eq!(picked[0], 2);
    assert_eq!(picked[1], 4);
}

fn test_cow_ord_and_tuple_debug() {
    let borrowed: Cow<'_, str> = Cow::Borrowed("abc");
    assert_eq!(borrowed.into_owned().as_str(), "abc");
    let owned: Cow<'_, str> = Cow::Owned(String::from("xyz"));
    assert_eq!(owned.into_owned().as_str(), "xyz");

    let a = Rec { opt: None, tag: 2 };
    let b = Rec { opt: Some(1), tag: 1 };
    let c = Rec { opt: Some(2), tag: 0 };
    assert_eq!(a.cmp(&b), Ordering::Less);
    assert_eq!(b.cmp(&c), Ordering::Less);
    assert_eq!(c.partial_cmp(&a), Some(Ordering::Greater));

    let v1 = vec![1i32, 2, 3];
    let v2 = vec![1i32, 2, 4];
    assert_eq!(v1.cmp(&v2), Ordering::Less);

    let pair = (String::from("grp"), vec![Num(1), Num(2)]);
    let mut out = String::new();
    let _ = write!(&mut out, "{:?}", pair);
    assert_eq!(out.as_str(), "(\"grp\", [1, 2])");

    let db = DbgRec { opt: Some(Num(1)), tag: Num(2) };
    let mut out_rec = String::new();
    let _ = write!(&mut out_rec, "{:?}", db);
    assert_eq!(out_rec.as_str(), "DbgRec { opt: Some(1), tag: 2 }");
}

fn main() {
    test_hashmap_entry_clone_eq_debug();
    test_str_patterns_and_iterators();
    test_cow_ord_and_tuple_debug();
}
