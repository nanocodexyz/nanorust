// RUN: rm -rf "%t" && mkdir -p "%t"
// RUN: grep -v '^//' "%s" > "%t/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); nf="$bd/nanorust-front"; sysroot=$(find "${NANORUST_HOME:-$HOME/.nanorust}/sysroot-export" -name "std-*.nrx" -printf "%h\n" | head -n 1); out=$("$nf" compile-crate "$2/lib.rs" --crate c53_stdlib_net_process_fd --edition 2024 --deps "$sysroot" --emit-obj "$2/out.o" --strict -v); echo "$out" | grep -q "sig_err=0 refused=0"; echo "$out" | grep -q "unresolved_ext=0"; test -s "$2/out.o"; echo "c53-stdlib-net-process-fd-ok"' _ "%nanorust" "%t" | %FileCheck "%s"
// CHECK: c53-stdlib-net-process-fd-ok

use std::fs::{DirBuilder, File};
use std::io::{self, Read, Write};
use std::net::{TcpListener, UdpSocket};
use std::os::fd::{AsFd, AsRawFd, OwnedFd};
use std::os::unix::fs::DirBuilderExt;
use std::os::unix::process::CommandExt;
use std::process::Command;
use std::rc::Rc;
use std::sync::Arc;
use std::thread::Thread;
use std::time::{Duration, SystemTimeError};

pub fn test_as_fd_variants(fd: &OwnedFd, f: &File, u: &UdpSocket, a: &Arc<OwnedFd>) -> i32 {
    fd.as_fd().as_raw_fd()
        + f.as_fd().as_raw_fd()
        + u.as_fd().as_raw_fd()
        + a.as_fd().as_raw_fd()
}

pub fn test_command_pipe_and_env(fd: OwnedFd) -> bool {
    let mut cmd = Command::new("/bin/true");
    cmd.arg0("custom_arg0").uid(1000).gid(1000).stdout(fd);
    unsafe {
        cmd.pre_exec(|| Ok(()));
    }
    let _ = std::env::var_os("PATH");
    true
}

pub fn test_net_and_dir_and_io(mut f: &File) -> io::Result<usize> {
    let mut db = DirBuilder::new();
    db.mode(0o755);
    let _ = db.create("/tmp/nonexistent_c53_probe_dir_ignored");
    let mut buf = [0u8; 8];
    let n = f.read(&mut buf)?;
    if let Ok(listener) = TcpListener::bind("127.0.0.1:0") {
        let mut inc = listener.incoming();
        let _ = inc.next();
    }
    Ok(n)
}

pub fn test_file_flush(f: &mut File) -> io::Result<()> {
    f.flush()
}

pub fn test_weak_arc_rc_and_thread(thr: &Thread, ste: &SystemTimeError) -> (usize, Duration) {
    let a = Arc::new(42u64);
    let w1 = Arc::downgrade(&a);
    let w2 = w1.clone();
    let sc = w2.strong_count();
    let up = w1.upgrade().map(|x| *x).unwrap_or(0) as usize;
    drop(w2);
    drop(w1);
    drop(a);
    let r = Rc::new(7u32);
    let rw = Rc::downgrade(&r);
    let rw2 = rw.clone();
    let rup = rw2.upgrade().map(|x| *x as usize).unwrap_or(0);
    drop(rw2);
    drop(rw);
    drop(r);
    thr.unpark();
    (sc + up + rup, ste.duration())
}
