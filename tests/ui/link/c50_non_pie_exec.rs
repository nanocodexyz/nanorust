// UNSUPPORTED: darwin
// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_STRICT=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-no-pie -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--threads=1 -o "%t.t1" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_STRICT=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-no-pie -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--threads=4 -o "%t.t4" "%s"
// RUN: python3 -c "import struct, sys; a=open(sys.argv[1],'rb').read(); b=open(sys.argv[2],'rb').read(); assert a == b, 'non-deterministic ET_EXEC output'; e_type, = struct.unpack_from('<H', a, 16); e_entry, = struct.unpack_from('<Q', a, 24); assert e_type == 2, f'expected ET_EXEC (2), got {e_type}'; assert e_entry >= 0x400000, f'expected entry >= 0x400000, got {hex(e_entry)}'" "%t.t1" "%t.t4"
// RUN: "%t.t4" | %FileCheck "%s"

// CHECK: non_pie_ok=true unwind_ok=true tls_ok=true

use std::cell::Cell;

thread_local! {
    static TLS_COUNTER: Cell<u64> = const { Cell::new(41) };
}

static TABLE: [&str; 2] = ["alpha_entry", "beta_entry"];

#[inline(never)]
fn may_panic(flag: bool) -> usize {
    if flag {
        panic!("expected non-pie unwind");
    }
    TABLE[0].len() + TABLE[1].len()
}

fn main() {
    let ok = may_panic(core::hint::black_box(false)) == 21;
    let unwound = std::panic::catch_unwind(|| may_panic(core::hint::black_box(true))).is_err();
    let tls_val = TLS_COUNTER.with(|c| {
        c.set(c.get() + 1);
        c.get()
    });
    println!("non_pie_ok={ok} unwind_ok={unwound} tls_ok={}", tls_val == 42);
}
