// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="ptr_write_unaligned"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/main.rs" --crate unaligned --edition 2024 --strict --emit-ir "$2/out.ir"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/out.ir"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/ptr_write_unaligned"
// CHECK: [[HALF:v[0-9]+]] = iconst.i16
// CHECK: store [[HALF]], {{.*}} align 1{{$}}
// CHECK-LABEL: "unaligned::patch"
// CHECK-COUNT-3: store {{.*}} align 1{{$}}

fn patch(dst: *mut u8, unsigned: u32, signed: i32, wide: u64) {
    unsafe {
        std::ptr::write_unaligned(dst.cast::<u32>(), unsigned.to_le());
        std::ptr::write_unaligned(dst.add(4).cast::<i32>(), signed.to_le());
        std::ptr::write_unaligned(dst.add(8).cast::<u64>(), wide.to_le());
    }
}

fn main() {
    let mut storage = [0xaaaa_aaaa_aaaa_aaaau64; 3];
    let base = storage.as_mut_ptr().cast::<u8>();
    unsafe {
        patch(base.add(1), 0x44332211, -2, 0x0807060504030201);
        let expected = [0xaau8, 0x11, 0x22, 0x33, 0x44, 0xfe, 0xff, 0xff, 0xff, 1, 2, 3, 4, 5, 6, 7, 8, 0xaa];
        for i in 0..expected.len() {
            assert!(*base.add(i) == expected[i]);
        }
        base.add(3).cast::<u16>().write_unaligned(0x5678u16.to_le());
        assert!(*base.add(2) == 0x22 && *base.add(3) == 0x78 && *base.add(4) == 0x56 && *base.add(5) == 0xfe);
        core::ptr::write_unaligned(base.add(1).cast::<()>(), ());
        assert!(*base.add(1) == 0x11);
    }
}
