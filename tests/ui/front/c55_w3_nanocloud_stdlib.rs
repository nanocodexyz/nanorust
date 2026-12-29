// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c55_w3_nanocloud_stdlib_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c55_w3_nanocloud_stdlib_bin" "%t" | FileCheck "%s"
// CHECK: c55-w3-nanocloud-stdlib-ok

use std::cell::{Cell, LazyCell};
use std::collections::{HashMap, HashSet};
use std::fmt::Debug;
use std::hash::{BuildHasherDefault, Hasher};
use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4, UdpSocket};
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;
use std::sync::{Mutex, RwLock};

#[derive(Default)]
struct MiniHasher(u64);

impl Hasher for MiniHasher {
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = self.0.wrapping_mul(31).wrapping_add(b as u64);
        }
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

struct CustomVec(Vec<i32>);

impl FromIterator<i32> for CustomVec {
    fn from_iter<T: IntoIterator<Item = i32>>(iter: T) -> Self {
        let mut out = Vec::new();
        for x in iter {
            out.push(x * 3);
        }
        CustomVec(out)
    }
}

impl<'a> IntoIterator for &'a CustomVec {
    type Item = &'a i32;
    type IntoIter = std::slice::Iter<'a, i32>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

thread_local! {
    static TL_PAIR: Cell<Option<(u64, u64)>> = const { Cell::new(None) };
}

fn path_parts(p: &str) -> Vec<String> {
    Path::new(p).iter().map(|s| s.to_str().unwrap().to_string()).collect()
}

fn path_parts_rev(p: &str) -> Vec<String> {
    let mut it = Path::new(p).iter();
    let mut out = Vec::new();
    while let Some(s) = it.next_back() {
        out.push(s.to_str().unwrap().to_string());
    }
    out
}

fn main() {
    let tmp_dir = std::env::args().nth(1).unwrap();

    let mut init_hits = 0u32;
    let lazy = LazyCell::new(|| {
        init_hits += 1;
        100u64 + 23
    });
    assert_eq!(*lazy, 123);
    assert_eq!(*LazyCell::force(&lazy), 123);
    assert_eq!(init_hits, 1);

    assert_eq!(TL_PAIR.get(), None);
    TL_PAIR.set(Some((11, 22)));
    assert_eq!(TL_PAIR.get(), Some((11, 22)));
    TL_PAIR.set(None);
    assert_eq!(TL_PAIR.get(), None);

    let mut mx = Mutex::new(String::from("hello"));
    mx.get_mut().unwrap().push_str("-world");
    assert_eq!(mx.into_inner().unwrap(), "hello-world");

    let mut rw = RwLock::new(40i32);
    *rw.get_mut().unwrap() += 2;
    assert_eq!(rw.into_inner().unwrap(), 42);

    let set: HashSet<&str, BuildHasherDefault<MiniHasher>> =
        ["alpha", "beta", "alpha", "gamma"].into_iter().collect();
    assert_eq!(set.len(), 3);
    assert!(set.contains("beta"));

    let map: HashMap<i32, i32, BuildHasherDefault<MiniHasher>> =
        [(1, 10), (2, 20), (1, 30)].into_iter().collect();
    assert_eq!(map.len(), 2);
    assert_eq!(map[&1], 30);
    assert_eq!(map[&2], 20);

    let cv: CustomVec = (1..=3).collect();
    assert_eq!(cv.0, vec![3, 6, 9]);
    let zipped: Vec<(usize, i32)> = (0usize..3).zip(&cv).map(|(i, &v)| (i, v)).collect();
    assert_eq!(zipped, vec![(0, 3), (1, 6), (2, 9)]);

    let r = 1usize..5usize;
    let dyn_dbg: &dyn Debug = &r;
    assert_eq!(format!("{:?}", dyn_dbg), "1..5");

    let mut cmd1 = Command::new("/bin/true");
    cmd1.process_group(0);
    let mut cmd2 = Command::new("/bin/true");
    CommandExt::process_group(&mut cmd2, 77);
    assert!(format!("{:?}", cmd1).contains("/bin/true"));
    assert!(format!("{:?}", cmd2).contains("/bin/true"));

    let bind_addr = SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::LOCALHOST, 0));
    let u1 = UdpSocket::bind(bind_addr).unwrap();
    let dst_addr = u1.local_addr().unwrap();
    let u2 = UdpSocket::bind(bind_addr).unwrap();
    u2.connect(dst_addr).unwrap();
    assert_eq!(u2.send(b"hello-udp").unwrap(), 9);
    let mut buf = [0u8; 32];
    let n = u1.recv(&mut buf).unwrap();
    assert_eq!(&buf[..n], b"hello-udp");

    let src_path = Path::new(&tmp_dir).join("copy_src.bin");
    let dst_path = Path::new(&tmp_dir).join("copy_dst.bin");
    let payload: Vec<u8> = (0..10000usize).map(|i| (i % 251) as u8).collect();
    std::fs::write(&src_path, &payload).unwrap();
    let mut sf = std::fs::File::open(&src_path).unwrap();
    let mut df = std::fs::File::create(&dst_path).unwrap();
    let copied = std::io::copy(&mut sf, &mut df).unwrap();
    assert_eq!(copied, payload.len() as u64);
    assert_eq!(std::fs::read(&dst_path).unwrap(), payload);

    assert_eq!(0u32.checked_ilog2(), None);
    assert_eq!(1u32.checked_ilog2(), Some(0));
    assert_eq!(8u32.checked_ilog2(), Some(3));
    assert_eq!(15u64.checked_ilog2(), Some(3));
    assert_eq!((1u128 << 100).checked_ilog2(), Some(100));
    assert_eq!((-5i32).checked_ilog2(), None);
    assert_eq!(0i32.checked_ilog2(), None);
    assert_eq!(16i32.checked_ilog2(), Some(4));
    assert_eq!((-1i128).checked_ilog2(), None);
    assert_eq!((1i128 << 70).checked_ilog2(), Some(70));

    assert_eq!(path_parts(""), Vec::<String>::new());
    assert_eq!(path_parts("/"), vec!["/"]);
    assert_eq!(path_parts("///"), vec!["/"]);
    assert_eq!(path_parts("."), vec!["."]);
    assert_eq!(path_parts("./"), vec!["."]);
    assert_eq!(path_parts("/."), vec!["/"]);
    assert_eq!(path_parts("/a/b/c.rs"), vec!["/", "a", "b", "c.rs"]);
    assert_eq!(path_parts("./foo/../bar/"), vec![".", "foo", "..", "bar"]);
    assert_eq!(path_parts("a/./b//c"), vec!["a", "b", "c"]);
    assert_eq!(path_parts_rev("/a/b/c.rs"), vec!["c.rs", "b", "a", "/"]);
    assert_eq!(path_parts_rev("./foo/../bar/"), vec!["bar", "..", "foo", "."]);
    let mut inter = Path::new("/x/y/z").iter();
    assert_eq!(inter.next().unwrap().to_str().unwrap(), "/");
    assert_eq!(inter.next_back().unwrap().to_str().unwrap(), "z");
    assert_eq!(inter.next().unwrap().to_str().unwrap(), "x");
    assert_eq!(inter.next_back().unwrap().to_str().unwrap(), "y");
    assert!(inter.next().is_none());

    println!("c55-w3-nanocloud-stdlib-ok");
}
