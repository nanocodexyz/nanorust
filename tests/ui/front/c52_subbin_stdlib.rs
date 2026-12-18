// RUN: rm -rf "%t" && mkdir -p "%t"
// RUN: grep -v '^//' "%s" > "%t/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); nf="$bd/nanorust-front"; sysroot=$(find "${NANORUST_HOME:-$HOME/.nanorust}/sysroot-export" -name "std-*.nrx" -printf "%h\n" | head -n 1); out=$("$nf" compile-crate "$2/lib.rs" --crate c52_subbin_stdlib --edition 2024 --deps "$sysroot" --emit-obj "$2/out.o" --strict -v); echo "$out" | grep -q "sig_err=0 refused=0"; echo "$out" | grep -q "unresolved_ext=0"; test -s "$2/out.o"; echo "c52-subbin-stdlib-ok"' _ "%nanorust" "%t" | %FileCheck "%s"
// CHECK: c52-subbin-stdlib-ok

use std::alloc::Layout;
use std::borrow::Cow;
use std::cell::{Cell, RefCell, UnsafeCell};
use std::collections::BTreeSet;
use std::fs::{Metadata, OpenOptions};
use std::io::{self, ErrorKind, IsTerminal};
use std::marker::PhantomData;
use std::fmt::{Debug, Formatter};
use std::net::{IpAddr, Ipv4Addr, SocketAddr, SocketAddrV6};
use std::os::fd::{AsFd, IntoRawFd, OwnedFd};
use std::os::unix::fs::{FileTypeExt, MetadataExt, OpenOptionsExt};
use std::process::ExitStatus;
use std::rc::Rc;
use std::sync::atomic::{self, Ordering as AtomicOrdering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

pub fn test_numeric_and_ordering(x: u64, y: u64, f: f64) -> u64 {
    let narrowed = u32::try_from(x).unwrap_or(0) as u64;
    let il = x.max(1).ilog2() as u64;
    let de = x.div_euclid(y.max(1));
    let mid = x.midpoint(y);
    let nm = x.checked_next_multiple_of(y.max(1)).unwrap_or(0);
    let np = x.checked_next_power_of_two().unwrap_or(0);
    let ord = x.cmp(&y);
    let flags = u64::from(ord.is_lt())
        + u64::from(ord.is_le())
        + u64::from(ord.is_gt())
        + u64::from(ord.is_ge())
        + u64::from(ord.is_eq())
        + u64::from(ord.is_ne());
    let in_r = (0.0..10.0).contains(&f) && (0.0..=10.0).contains(&f);
    narrowed
        .wrapping_add(il)
        .wrapping_add(de)
        .wrapping_add(mid)
        .wrapping_add(nm)
        .wrapping_add(np)
        .wrapping_add(flags)
        .wrapping_add(u64::from(in_r))
}

pub fn test_option_result_char(opt: Option<u32>, res: Result<u32, u32>, c: char, b: u8) -> u32 {
    let a = opt.is_none_or(|v| v > 1);
    let ok = res.is_ok_and(|v| v > 2);
    let er = res.is_err_and(|e| e == 0);
    let mo = res.map_or(7u32, |v| v + 1);
    let lc = c.to_lowercase().next().unwrap_or(c);
    let uc = c.to_uppercase().next().unwrap_or(c);
    let cflags = u32::from(c.is_ascii_punctuation())
        + u32::from(c.is_lowercase())
        + u32::from(c.is_uppercase())
        + u32::from(c.is_numeric())
        + u32::from(b.is_ascii_punctuation())
        + u32::from(b.eq_ignore_ascii_case(&b'a'))
        + u32::from(b.to_ascii_lowercase())
        + u32::from(b.to_ascii_uppercase())
        + u32::from(lc == uc);
    let lower_bytes = b"AbC".to_ascii_lowercase();
    mo + u32::from(a) + u32::from(ok) + u32::from(er) + cflags + lower_bytes.len() as u32
}

pub fn test_btree_and_iters(xs: &[u8]) -> usize {
    let mut set = BTreeSet::new();
    set.extend(vec![1usize, 2, 3]);
    set.extend([4usize, 5]);
    set.retain(|v| *v % 2 == 1);
    let sets = [set];
    let flat_count = sets.iter().flatten().count();
    let mw: Vec<u8> = xs.iter().copied().map_while(|b| if b < 10 { Some(b + 1) } else { None }).collect();
    let sp_count = xs.split(|b| *b == 0).count();
    let back_sum: usize = [1usize, 2, 3, 4]
        .iter()
        .copied()
        .filter_map(|v| if v > 1 { Some(v * 2) } else { None })
        .rev()
        .sum();
    flat_count + mw.len() + sp_count + back_sum
}

pub fn test_net_time_slices(sa: SocketAddr, v6: SocketAddrV6, buf: &[u8], vec_buf: &mut Vec<u8>) -> usize {
    let ip = sa.ip();
    let port = sa.port() as usize;
    let oct_sum = match ip {
        IpAddr::V4(a) => a.octets()[0] as usize,
        IpAddr::V6(a) => a.octets()[0] as usize,
    };
    let v4_ip = Ipv4Addr::from([127, 0, 0, 1]);
    let v6_extra = v6.flowinfo() as usize + v6.scope_id() as usize + v4_ip.octets()[3] as usize;
    let d0 = Duration::default();
    let d1 = Duration::new(1, 500);
    let d2 = d0 + d1;
    let d3 = d2 - d0;
    let now = Instant::now();
    let same = now == now;
    let spare = vec_buf.spare_capacity_mut().len();
    let arr = [1u32, 2, 3, 4];
    let refs = arr.each_ref();
    let last = buf.last_chunk::<4>().map_or(0, |c| c[0] as usize);
    let first = buf.split_first_chunk::<4>().map_or(0, |(h, t)| h[0] as usize + t.len());
    let sz = std::mem::size_of_val(buf) + std::mem::size_of_val(&arr);
    let bb = std::hint::black_box(sz);
    atomic::compiler_fence(AtomicOrdering::SeqCst);
    let uc = UnsafeCell::new(9u32);
    let raw = UnsafeCell::raw_get(&uc as *const _);
    let mut tmp = [0u8; 4];
    unsafe { tmp.as_mut_ptr().write_bytes(1, 4) };
    port + oct_sum + v6_extra + d3.as_secs() as usize + usize::from(same) + spare + *refs[0] as usize + last + first + bb + usize::from(!raw.is_null()) + tmp[0] as usize
}

pub fn test_defaults_debug_and_os(meta: &Metadata, st: ExitStatus, f: &mut Formatter<'_>) -> std::fmt::Result {
    let _c: Cow<'static, str> = Cow::default();
    let _b: Box<u32> = Box::default();
    let _rc = Rc::new(RefCell::new(42u32));
    let _cell = Cell::new(7u32).clone();
    let _pd: PhantomData<u32> = PhantomData;
    let _mx = Mutex::new(1u32);
    let lay = Layout::from_size_align(8, 8).unwrap();
    let _eq_lay = lay == lay.clone();
    let _eq_st = st == st;
    let _rdev = meta.rdev();
    let _blk = meta.blksize();
    let ft = meta.file_type();
    let _ft_bits = ft.is_block_device() || ft.is_char_device() || ft.is_fifo() || ft.is_socket();
    let mut oo = OpenOptions::new();
    oo.custom_flags(0);
    let _err = io::Error::from(ErrorKind::Other);
    let _os_err = io::Error::from_raw_os_error(2);
    let _tty = io::stdin().is_terminal();
    if let Ok((r, w)) = io::pipe() {
        let fd = OwnedFd::from(r);
        let _b = fd.as_fd();
        let _raw = w.into_raw_fd();
    }
    Debug::fmt(&_rc, f)?;
    Debug::fmt(&_pd, f)?;
    Debug::fmt(&_mx, f)?;
    Debug::fmt(&lay, f)
}
