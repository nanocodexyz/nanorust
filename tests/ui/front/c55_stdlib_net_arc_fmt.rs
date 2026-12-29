// RUN: rm -rf "%t" && mkdir -p "%t/crate/src" "%t/home"
// RUN: printf '[package]\nname = "c55_net_arc_fmt"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/crate/src/main.rs"
// RUN: sh -c 'set -eu; env PATH="/usr/bin:/bin" HOME="$HOME" NANORUST_HOME="$2/home" NANORUST_MAX_THREADS=2 CARGO_TARGET_DIR="$2/target" NANORUST_STORE="$2/store" "$1" build --manifest-path "$2/crate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/target/debug/c55_net_arc_fmt" | FileCheck "%s"
// CHECK: c55-stdlib-net-arc-fmt-ok

use core::fmt::{self, Debug, Display};
use core::hash::{Hash, Hasher};
use core::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};
use core::num::NonZeroU32;
use core::time::Duration;
use std::collections::BTreeMap;
use std::ffi::{CStr, CString, OsStr, OsString};
use std::hash::DefaultHasher;
use std::io::ErrorKind;
use std::path::{Path, PathBuf, StripPrefixError};
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Weak};
use std::task::{Wake, Waker};

#[derive(Debug)]
struct DebugBag {
    arc_n: Arc<u32>,
    arc_s: Arc<str>,
    arc_p: Arc<Path>,
    weak_n: Weak<u32>,
    weak_p: Weak<Path>,
    kind: ErrorKind,
    ip: IpAddr,
    sa: SocketAddr,
    strip: StripPrefixError,
}

struct CountWaker {
    wakes: AtomicUsize,
    by_ref: AtomicUsize,
    drops: Arc<AtomicUsize>,
}

impl Wake for CountWaker {
    fn wake(self: Arc<Self>) {
        self.wakes.fetch_add(1, Ordering::SeqCst);
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.by_ref.fetch_add(1, Ordering::SeqCst);
    }
}

impl Drop for CountWaker {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::SeqCst);
    }
}

struct FmtProbe;

impl Display for FmtProbe {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let w = f.width().unwrap_or(999);
        let p = f.precision().unwrap_or(888);
        write!(f, "w={w},p={p}")
    }
}

fn test_try_from_into() {
    let bx: Box<[u16]> = vec![10u16, 20, 30, 40].into_boxed_slice();
    let arr: Box<[u16; 4]> = bx.try_into().unwrap();
    assert_eq!(arr[0], 10);
    assert_eq!(arr[3], 40);

    let bx_bad: Box<[u16]> = vec![1u16, 2].into_boxed_slice();
    let err: Result<Box<[u16; 4]>, Box<[u16]>> = bx_bad.try_into();
    assert!(err.is_err());

    let bx_tf: Box<[u8]> = vec![5u8, 6, 7].into_boxed_slice();
    let arr_tf: Box<[u8; 3]> = TryFrom::try_from(bx_tf).unwrap();
    assert_eq!(arr_tf[1], 6);

    let v_ok: Result<u8, _> = 255u32.try_into();
    assert_eq!(v_ok.unwrap(), 255u8);
    let v_err: Result<u8, _> = 256u32.try_into();
    assert!(v_err.is_err());

    let s2u_ok: Result<u64, _> = 42i64.try_into();
    assert_eq!(s2u_ok.unwrap(), 42u64);
    let s2u_err: Result<u64, _> = (-1i64).try_into();
    assert!(s2u_err.is_err());

    let u2s_ok: Result<i8, _> = 127u16.try_into();
    assert_eq!(u2s_ok.unwrap(), 127i8);
    let u2s_err: Result<i8, _> = 128u16.try_into();
    assert!(u2s_err.is_err());

    let i128_ok: Result<i64, _> = (-1000i128).try_into();
    assert_eq!(i128_ok.unwrap(), -1000i64);
    let u128_err: Result<u64, _> = (u128::from(u64::MAX) + 1).try_into();
    assert!(u128_err.is_err());
    let wide_ok: Result<u128, _> = 99usize.try_into();
    assert_eq!(wide_ok.unwrap(), 99u128);

    assert_eq!(NonZeroU32::try_from(7u32).unwrap().get(), 7);
    assert!(NonZeroU32::try_from(0u32).is_err());
    assert_eq!(char::try_from(65u32).unwrap(), 'A');
    assert!(char::try_from(0xd800u32).is_err());
    assert_eq!(u8::try_from('Z').unwrap(), b'Z');
    assert!(u8::try_from('é').is_ok());
}

fn test_net_types() {
    let v4 = Ipv4Addr::new(127, 0, 0, 1);
    assert!(v4.is_loopback());
    assert!(!v4.is_unspecified());
    assert_eq!(v4.to_bits(), 0x7f00_0001);
    assert_eq!(Ipv4Addr::from_bits(0x7f00_0001), v4);
    assert!(Ipv4Addr::new(10, 0, 0, 1).is_private());
    assert!(Ipv4Addr::new(192, 168, 1, 1).is_private());
    assert!(Ipv4Addr::new(169, 254, 1, 1).is_link_local());
    assert!(Ipv4Addr::new(224, 0, 0, 1).is_multicast());
    assert!(Ipv4Addr::new(255, 255, 255, 255).is_broadcast());

    let v6 = Ipv6Addr::new(0, 0, 0, 0, 0, 0, 0, 1);
    assert!(v6.is_loopback());
    assert!(!v6.is_unspecified());
    assert_eq!(v6.segments(), [0, 0, 0, 0, 0, 0, 0, 1]);
    assert_eq!(v6.to_bits(), 1u128);
    assert_eq!(Ipv6Addr::from_bits(1u128), v6);

    let ip4 = IpAddr::from(v4);
    assert!(ip4.is_ipv4() && !ip4.is_ipv6() && ip4.is_loopback());
    let ip4_arr = IpAddr::from([127u8, 0, 0, 1]);
    assert!(ip4 == ip4_arr);

    let ip6 = IpAddr::from(v6);
    assert!(ip6.is_ipv6() && !ip6.is_ipv4() && ip6.is_loopback());
    let ip6_segs = IpAddr::from([0u16, 0, 0, 0, 0, 0, 0, 1]);
    assert!(ip6 == ip6_segs);
    let ip6_bytes = IpAddr::from([0u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
    assert!(ip6 == ip6_bytes);

    let mut sav4 = SocketAddrV4::new(v4, 8080);
    assert_eq!(sav4.port(), 8080);
    sav4.set_port(9090);
    assert_eq!(sav4.port(), 9090);
    let sav4_b = SocketAddrV4::new(v4, 9090);
    assert!(sav4 == sav4_b);

    let mut sav6 = SocketAddrV6::new(v6, 443, 1, 2);
    assert_eq!(sav6.flowinfo(), 1);
    assert_eq!(sav6.scope_id(), 2);
    sav6.set_flowinfo(3);
    sav6.set_scope_id(4);
    assert_eq!(sav6.flowinfo(), 3);
    assert_eq!(sav6.scope_id(), 4);

    let mut sa = SocketAddr::from(([127u8, 0, 0, 1], 8080u16));
    assert!(sa.is_ipv4());
    assert_eq!(sa.port(), 8080);
    sa.set_port(7070);
    assert_eq!(sa.port(), 7070);
    sa.set_ip(ip6);
    assert!(sa.is_ipv6());
    assert_eq!(sa.port(), 7070);
    let sa2 = SocketAddr::from(sav4);
    assert!(sa2.is_ipv4() && sa2.port() == 9090);
    let sa3 = SocketAddr::from(sav6);
    assert!(sa3.is_ipv6() && sa3.port() == 443);
}

fn test_unsized_arc_rc_weak_and_debug() {
    let ap: Arc<Path> = Arc::from(Path::new("/tmp/foo"));
    let ap2 = Arc::clone(&ap);
    assert!(ap == ap2);
    assert_eq!(&*ap, Path::new("/tmp/foo"));
    assert!(!Arc::as_ptr(&ap).is_null());
    let wp: Weak<Path> = Arc::downgrade(&ap);
    let up = wp.upgrade().unwrap();
    assert!(up == ap);

    let ap_buf: Arc<Path> = Arc::from(PathBuf::from("/tmp/foo"));
    assert!(ap == ap_buf);

    let ao: Arc<OsStr> = Arc::from(OsStr::new("hello_os"));
    let ao2: Arc<OsStr> = Arc::from(OsString::from("hello_os"));
    assert!(ao == ao2);
    assert_eq!(&*ao, OsStr::new("hello_os"));

    let rc_p: Rc<Path> = Rc::from(Path::new("/var/log"));
    let rc_p2 = Rc::clone(&rc_p);
    assert!(rc_p == rc_p2);

    let cstr = CString::new("abc").unwrap();
    let ac: Arc<CStr> = Arc::from(cstr.as_c_str());
    let ac2: Arc<CStr> = Arc::from(cstr);
    assert!(ac == ac2);

    let astr: Arc<str> = Arc::from("arc_hello");
    assert_eq!(&*astr, "arc_hello");

    let aslice: Arc<[u32]> = Arc::from(&[1u32, 2, 3][..]);
    let aslice2: Arc<[u32]> = Arc::from(vec![1u32, 2, 3]);
    assert!(aslice == aslice2);
    assert_eq!(aslice.len(), 3);

    let cyc = Arc::new_cyclic(|_w: &Weak<u32>| 77u32);
    assert_eq!(*cyc, 77);

    let strip_err: StripPrefixError = unsafe { core::mem::transmute(()) };
    let bag = DebugBag {
        arc_n: Arc::new(42),
        arc_s: Arc::from("dbg_str"),
        arc_p: Arc::from(Path::new("/dbg/path")),
        weak_n: Arc::downgrade(&Arc::new(9)),
        weak_p: wp,
        kind: ErrorKind::NotFound,
        ip: IpAddr::from([10u8, 0, 0, 1]),
        sa: SocketAddr::from(([10u8, 0, 0, 1], 80u16)),
        strip: strip_err,
    };
    let s = format!("{bag:?}");
    assert!(s.contains("42"));
    assert!(s.contains("dbg_str"));
    assert!(s.contains("/dbg/path"));
    assert!(s.contains("(Weak)"));
    assert!(s.contains("10.0.0.1:80"));
    assert!(s.contains("StripPrefixError"));
}

fn test_waker_hash_result_string_fmt_float_misc() {
    let drops = Arc::new(AtomicUsize::new(0));
    let cw = Arc::new(CountWaker {
        wakes: AtomicUsize::new(0),
        by_ref: AtomicUsize::new(0),
        drops: Arc::clone(&drops),
    });
    let waker = Waker::from(Arc::clone(&cw));
    waker.wake_by_ref();
    let waker2 = waker.clone();
    waker.wake();
    waker2.wake();
    assert_eq!(cw.by_ref.load(Ordering::SeqCst), 1);
    assert_eq!(cw.wakes.load(Ordering::SeqCst), 2);
    drop(cw);
    assert_eq!(drops.load(Ordering::SeqCst), 1);

    let mut h1 = DefaultHasher::new();
    let mut h2 = DefaultHasher::new();
    "hello".hash(&mut h1);
    String::from("hello").hash(&mut h2);
    assert_eq!(h1.finish(), h2.finish());
    let mut h3 = DefaultHasher::new();
    (123u32, "abc").hash(&mut h3);
    assert_ne!(h3.finish(), 0);

    let r_ok: Result<u32, &str> = Ok(10);
    let r_err: Result<u32, &str> = Err("bad");
    assert_eq!(r_ok.or(Err::<u32, u32>(1)).unwrap(), 10);
    assert_eq!(r_err.or(Ok::<u32, u32>(20)).unwrap(), 20);
    assert_eq!(r_ok.and(Ok::<&str, &str>("yes")).unwrap(), "yes");
    assert_eq!(r_err.and(Ok::<&str, &str>("yes")).unwrap_err(), "bad");

    let sc = String::from('λ');
    assert_eq!(sc, "λ");

    let p_plain = format!("{}", FmtProbe);
    assert_eq!(p_plain, "w=999,p=888");
    let p_wp = format!("{:12.4}", FmtProbe);
    assert_eq!(p_wp, "w=12,p=4");

    assert_eq!(3.5f64.signum(), 1.0f64);
    assert_eq!((-3.5f64).signum(), -1.0f64);
    assert_eq!(0.0f64.signum(), 1.0f64);
    assert_eq!((-0.0f64).signum(), -1.0f64);
    assert!(f64::NAN.signum().is_nan());
    assert_eq!((-2.0f32).signum(), -1.0f32);
    assert!(f32::NAN.signum().is_nan());

    let bm = BTreeMap::from([(1u32, 10u32), (2, 20)]);
    assert_eq!(bm.len(), 2);
    assert_eq!(*bm.get(&2).unwrap(), 20);

    let d64 = Duration::from_secs_f64(1.5);
    assert_eq!(d64.as_millis(), 1500);
    let d32 = Duration::from_secs_f32(2.25);
    assert_eq!(d32.as_millis(), 2250);
}

fn main() {
    test_try_from_into();
    test_net_types();
    test_unsized_arc_rc_weak_and_debug();
    test_waker_hash_result_string_fmt_float_misc();
    println!("c55-stdlib-net-arc-fmt-ok");
}
