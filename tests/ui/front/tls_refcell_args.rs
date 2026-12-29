// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="tls_refcell_args"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/tls_refcell_args"

use std::cell::RefCell;
use std::ffi::CString;

thread_local! {
    static ARGS: RefCell<Vec<CString>> = const { RefCell::new(Vec::new()) };
}

fn arg(index: usize) -> *const u8 {
    ARGS.with_borrow(|args| {
        if args.is_empty() && index == 0 {
            return c"nanorust-jit".as_ptr().cast();
        }
        args.get(index).map_or(std::ptr::null(), |arg| arg.as_ptr().cast())
    })
}

fn main() {
    let saved = ARGS.replace(vec![CString::new("one").unwrap(), CString::new("two").unwrap()]);
    assert!(unsafe { *arg(1) } == b't');
    assert!(arg(2).is_null());
    let thread = std::thread::spawn(|| {
        assert!(unsafe { *arg(0) } == b'n');
        ARGS.set(vec![CString::new("worker").unwrap()]);
        let first = unsafe { *arg(0) };
        ARGS.set(Vec::new());
        first
    });
    assert!(thread.join().unwrap() == b'w');
    assert!(unsafe { *arg(0) } == b'o');
    ARGS.set(saved);
    assert!(unsafe { *arg(0) } == b'n');
}
