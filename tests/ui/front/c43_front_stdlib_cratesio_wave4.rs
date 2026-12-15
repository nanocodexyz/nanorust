// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/libcrate/src" "%t/bincrate/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c43_w4"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c43_cf_w4_lib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/libcrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/libcrate/src/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); for n in 1 2 4; do env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS="$n" CARGO_TARGET_DIR="$2/t$n" NANORUST_STORE="$2/s$n" "$1" build --lib --manifest-path "$2/libcrate/Cargo.toml"; done; r1=$(find "$2/t1/debug" -name "libc43_cf_w4_lib*.rlib" | head -n 1); r2=$(find "$2/t2/debug" -name "libc43_cf_w4_lib*.rlib" | head -n 1); r4=$(find "$2/t4/debug" -name "libc43_cf_w4_lib*.rlib" | head -n 1); test -n "$r1" && test -n "$r2" && test -n "$r4"; cmp "$r1" "$r2"; cmp "$r1" "$r4"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c43_cf_w4_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/bincrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/bincrate/src/main.rs"
// RUN: printf '\nfn main() { verify_all(); }\n' >> "%t/bincrate/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=4 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/bincrate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c43_cf_w4_bin" | FileCheck "%s"
// CHECK: c43-front-stdlib-wave4-ok

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::ffi::{CString, OsStr, OsString};
use std::hash::{DefaultHasher, Hasher};
use std::io::{self, BufRead, BufReader, BufWriter, ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::Duration;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pair<T>(pub T, pub T);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item<T> {
    Empty,
    Single(T),
    Named { label: String, val: T },
}

pub fn verify_all() {
    let pb = PathBuf::from("/tmp/dir/file.txt");
    let opt_pb: Option<PathBuf> = Some(pb.clone());
    assert_eq!(opt_pb.as_deref().unwrap().to_str(), Some("/tmp/dir/file.txt"));
    let res_pb: Result<PathBuf, u32> = Ok(pb.clone());
    assert_eq!(res_pb.as_deref().unwrap().to_str(), Some("/tmp/dir/file.txt"));
    let opt_os: Option<OsString> = Some(OsStr::new("hello").to_os_string());
    assert_eq!(opt_os.as_deref().unwrap().to_str(), Some("hello"));
    assert_eq!(pb.as_path().to_str(), Some("/tmp/dir/file.txt"));
    assert_eq!(pb.as_os_str().to_str(), Some("/tmp/dir/file.txt"));
    assert!(pb.ends_with("file.txt"));
    assert_eq!(pb.with_file_name("other.rs").to_str(), Some("/tmp/dir/other.rs"));

    let mut anc_count = 0usize;
    for _p in Path::new("/a/b/c").ancestors() {
        anc_count += 1;
    }
    assert_eq!(anc_count, 4);

    let os_vec: Vec<&OsStr> = vec![OsStr::new("one"), OsStr::new("two")];
    let os_dbg = format!("{os_vec:?}");
    assert!(os_dbg.contains("one"));
    assert!(os_dbg.contains("two"));

    let d = Duration::from_millis(1234);
    assert_eq!(d.as_micros(), 1_234_000);
    assert_eq!(d.subsec_millis(), 234);
    assert_eq!(d.subsec_micros(), 234_000);
    assert!(d.as_secs_f32() > 1.2);
    let d2 = d * 2u32;
    assert_eq!(d2.as_millis(), 2468);
    let d3 = d2 / 2u32;
    assert_eq!(d3.as_millis(), 1234);

    let mut pmap: HashMap<PathBuf, u32> = HashMap::new();
    pmap.insert(PathBuf::from("/x/y"), 10);
    pmap.insert(PathBuf::from("/a/b"), 20);
    assert_eq!(pmap.get(Path::new("/x/y")), Some(&10u32));
    assert_eq!(pmap.get(Path::new("/missing")), None);

    let mut hset: HashSet<String> = HashSet::new();
    hset.insert(String::from("alpha"));
    hset.insert(String::from("beta"));
    let mut ref_len_sum = 0usize;
    for s in hset.iter() {
        ref_len_sum += s.len();
    }
    assert_eq!(ref_len_sum, 9);
    let mut owned_len_sum = 0usize;
    for s in hset.into_iter() {
        owned_len_sum += s.len();
    }
    assert_eq!(owned_len_sum, 9);

    let mut bmap: BTreeMap<u32, String> = BTreeMap::new();
    bmap.insert(1, String::from("a"));
    bmap.insert(2, String::from("b"));
    bmap.insert(3, String::from("c"));
    assert_eq!(bmap.pop_first(), Some((1u32, String::from("a"))));
    assert_eq!(bmap.pop_last(), Some((3u32, String::from("c"))));
    assert_eq!(bmap.len(), 1);
    let mut bmap2: BTreeMap<u32, String> = BTreeMap::new();
    bmap2.insert(4, String::from("d"));
    bmap.extend(bmap2);
    assert_eq!(bmap.len(), 2);

    let mut bset: BTreeSet<u32> = BTreeSet::new();
    bset.insert(1);
    let mut bset2: BTreeSet<u32> = BTreeSet::new();
    bset2.insert(2);
    bset2.insert(3);
    bset.extend(bset2);
    assert_eq!(bset.len(), 3);

    let rev_lines: Vec<&str> = "first\r\nsecond\nthird\n".lines().rev().collect();
    assert_eq!(rev_lines.len(), 3);
    assert_eq!(rev_lines[0], "third");
    assert_eq!(rev_lines[1], "second");
    assert_eq!(rev_lines[2], "first");

    assert_eq!("ababa".matches("ab").count(), 2);
    assert_eq!("ababa".matches('a').count(), 3);
    assert_eq!([10u32, 20, 30, 40].iter().position(|&x| x == 30), Some(2usize));
    assert_eq!([10u32, 20, 30].iter().copied().last(), Some(30u32));
    assert_eq!("abc".chars().last(), Some('c'));

    let mut v = vec![1u32, 2, 3, 4, 5, 6];
    v.retain(|&x| x % 2 == 0);
    assert_eq!(v, vec![2, 4, 6]);
    v.extend_from_within(0usize..2usize);
    assert_eq!(v, vec![2u32, 4, 6, 2, 4]);
    v.shrink_to(5);
    assert!(v.capacity() >= 5);

    let mut s = String::from("hello world");
    s.insert_str(5, " big");
    assert_eq!(s, "hello big world");
    s.replace_range(6usize..9usize, "tiny");
    assert_eq!(s, "hello tiny world");

    let mut dq: VecDeque<u32> = VecDeque::default();
    dq.push_back(1);
    dq.push_back(2);
    dq.push_front(0);
    let dq2 = dq.clone();
    let fwd: Vec<u32> = dq2.iter().copied().collect();
    assert_eq!(fwd, vec![0u32, 1, 2]);
    let bwd: Vec<u32> = dq2.iter().rev().copied().collect();
    assert_eq!(bwd, vec![2u32, 1, 0]);

    let pieces: &[&[u32]] = &[&[1u32, 2], &[3u32, 4, 5]];
    let joined: Vec<u32> = pieces.concat();
    assert_eq!(joined, vec![1u32, 2, 3, 4, 5]);
    let raw_bytes: &[u8] = &[1u8, 2, 3, 4];
    let arr_ref: &[u8; 4] = raw_bytes.try_into().unwrap();
    assert_eq!(arr_ref[3], 4);
    let (pre, mid, suf) = unsafe { raw_bytes.align_to::<u16>() };
    assert_eq!(pre.len() + mid.len() * 2 + suf.len(), 4);

    let cell: OnceCell<u32> = OnceCell::new();
    assert_eq!(cell.get(), None);
    let r = cell.get_or_init(|| 99);
    assert_eq!(*r, 99);
    assert_eq!(cell.get(), Some(&99u32));

    let mx: Mutex<u32> = Mutex::new(0u32);
    assert_eq!(*mx.lock().unwrap(), 0);

    assert!((5usize..3usize).is_empty());
    assert!(!(1usize..3usize).is_empty());
    assert!((5usize..=3usize).is_empty());
    assert!(!(3usize..=3usize).is_empty());
    assert!(100u128 < 200u128);
    assert_eq!(1.0f32.to_bits(), 0x3f80_0000);
    assert_eq!(1.0f64.to_bits(), 0x3ff0_0000_0000_0000);
    assert!(Box::new(1u32) < Box::new(2u32));

    let tmp_path = std::env::temp_dir().join("c43_stdlib_wave4_io.txt");
    {
        let f = std::fs::File::options()
            .write(true)
            .create(true)
            .truncate(true)
            .open(&tmp_path)
            .unwrap();
        let mut bw = BufWriter::new(f);
        bw.write_all(b"line1\nline2\r\nline3").unwrap();
    }
    {
        let f = std::fs::File::open(&tmp_path).unwrap();
        let mut br = BufReader::with_capacity(8, f);
        let _inner_ref = br.get_ref();
        let mut first_line = String::new();
        let n1 = br.read_line(&mut first_line).unwrap();
        assert_eq!(n1, 6);
        assert_eq!(first_line, "line1\n");
        let rest_lines: Vec<String> = br.lines().map(|l| l.unwrap()).collect();
        assert_eq!(rest_lines.len(), 2);
        assert_eq!(rest_lines[0], "line2");
        assert_eq!(rest_lines[1], "line3");
    }
    {
        let f = std::fs::File::open(&tmp_path).unwrap();
        let mut br2 = BufReader::new(f);
        let mut part = Vec::new();
        assert_eq!(br2.read_until(b'\n', &mut part).unwrap(), 6);
        assert_eq!(part.as_slice(), b"line1\n".as_slice());
        let mut tail = Vec::new();
        assert_eq!(br2.read_to_end(&mut tail).unwrap(), 12);
        assert_eq!(tail.as_slice(), b"line2\r\nline3".as_slice());
    }
    let _ = std::fs::remove_file(&tmp_path);

    let e1 = io::Error::from(ErrorKind::NotFound);
    assert_eq!(e1.kind(), ErrorKind::NotFound);
    assert_eq!(e1.raw_os_error(), None);
    let e2 = io::Error::new(ErrorKind::InvalidInput, String::from("bad"));
    assert_eq!(e2.kind(), ErrorKind::InvalidInput);

    let mut h1 = DefaultHasher::new();
    h1.write(b"tempo");
    h1.write_u64(42);
    let mut h2 = DefaultHasher::new();
    h2.write(b"tempo");
    h2.write_u64(42);
    assert_eq!(h1.finish(), h2.finish());

    assert!(b'a'.is_ascii_lowercase());
    assert!(b'Z'.is_ascii_uppercase());
    assert_eq!(b'a'.to_ascii_uppercase(), b'A');
    assert_eq!('z'.to_ascii_uppercase(), 'Z');
    assert!("ascii123".is_ascii());

    let a1: Arc<[u8]> = Arc::from(&b"hello"[..]);
    let a2: Arc<[u8]> = Arc::from(&b"hello"[..]);
    let a3: Arc<[u8]> = Arc::from(&b"world"[..]);
    assert!(a1 == a2);
    assert!(!(a1 == a3));

    let cs = CString::new("hello").unwrap();
    assert_eq!(cs.to_bytes(), b"hello".as_slice());
    assert!(CString::new("bad\0nul").is_err());

    let p = Pair(1u32, 2u32);
    assert_eq!(p.clone(), Pair(1u32, 2u32));
    let it = Item::Named {
        label: String::from("k"),
        val: 7u32,
    };
    assert_eq!(it.clone(), Item::Named { label: String::from("k"), val: 7u32 });

    println!("c43-front-stdlib-wave4-ok");
}
