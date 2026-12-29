// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="ptr_write_unaligned_move"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/ptr_write_unaligned_move"

use std::sync::atomic::{AtomicU32, Ordering};

static DROPS: AtomicU32 = AtomicU32::new(0);

struct Payload([u64; 3]);

impl Drop for Payload {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

fn main() {
    let mut storage = [0xaaaa_aaaa_aaaa_aaaau64; 4];
    let base = storage.as_mut_ptr().cast::<u8>();
    unsafe {
        let dst = base.add(1).cast::<Payload>();
        std::ptr::write_unaligned(dst, Payload([1, 2, 3]));
        dst.write_unaligned(Payload([4, 5, 6]));
        assert!(DROPS.load(Ordering::SeqCst) == 0);
        let value = std::ptr::read_unaligned(dst);
        assert!(value.0[0] == 4 && value.0[1] == 5 && value.0[2] == 6);
        assert!(*base == 0xaa && *base.add(25) == 0xaa);
        drop(value);
        assert!(DROPS.load(Ordering::SeqCst) == 1);
        let pair = base.add(1).cast::<(u64, u64)>();
        std::ptr::write_unaligned(pair, (27u64, 42u64));
        let result = std::ptr::read_unaligned(pair);
        assert!(result.0 == 27 && result.1 == 42);
    }
}
