// RUN: rm -rf "%t" && mkdir -p "%t/crate/src" "%t/bad/src" "%t/home"
// RUN: printf '[package]\nname = "c55_selfhost_ok"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/crate/src/main.rs"
// RUN: sh -c 'set -eu; env PATH="/usr/bin:/bin" HOME="$HOME" NANORUST_HOME="$2/home" NANORUST_MAX_THREADS=2 CARGO_TARGET_DIR="$2/target" NANORUST_STORE="$2/store" "$1" build --manifest-path "$2/crate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/target/debug/c55_selfhost_ok" | FileCheck "%s"
// RUN: printf '[package]\nname = "c55_selfhost_bad"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/bad/Cargo.toml"
// RUN: printf 'fn main() {\n    let mut buf = [0u8; 8];\n    let rest = buf.as_mut_slice();\n    let (_, after_pad) = rest.split_at_mut(2);\n    let (mine, _) = after_pad.split_at_mut(2);\n    after_pad[0] = 1;\n    mine[0] = 2;\n}\n' > "%t/bad/src/main.rs"
// RUN: sh -c 'set -eu; if env PATH="/usr/bin:/bin" HOME="$HOME" NANORUST_HOME="$2/home" NANORUST_MAX_THREADS=2 CARGO_TARGET_DIR="$2/target_bad" NANORUST_STORE="$2/store" "$1" build --manifest-path "$2/bad/Cargo.toml" >"$2/bad.out" 2>&1; then echo "unexpected success"; exit 1; fi; grep -q "after_pad" "$2/bad.out"' _ "%nanorust" "%t"
// CHECK: c55-selfhost-copy-try-into-and-borrowck-ok

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct VReg(u32);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Pair {
    reg: VReg,
    lane: u16,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tag {
    A,
    B(u32),
}

struct NonCopy {
    label: String,
    val: u32,
}

fn test_copy_adt_slice_try_into() {
    let regs = [VReg(10), VReg(20), VReg(30), VReg(40), VReg(50)];
    let arr: [VReg; 4] = regs[1..5].try_into().expect("4 regs");
    assert_eq!(arr, [VReg(20), VReg(30), VReg(40), VReg(50)]);
    let err: Result<[VReg; 4], _> = regs[0..3].try_into();
    assert!(err.is_err());

    let pairs = [
        Pair { reg: VReg(1), lane: 2 },
        Pair { reg: VReg(3), lane: 4 },
    ];
    let p_arr = <[Pair; 2]>::try_from(&pairs[..]).expect("2 pairs");
    assert_eq!(p_arr[0].reg.0, 1);
    assert_eq!(p_arr[1].lane, 4);

    let tags = [Tag::A, Tag::B(7), Tag::B(9)];
    let t_arr: [Tag; 3] = tags[..].try_into().expect("3 tags");
    assert_eq!(t_arr, [Tag::A, Tag::B(7), Tag::B(9)]);

    let mut non_copy = [
        NonCopy { label: String::from("x"), val: 1 },
        NonCopy { label: String::from("y"), val: 2 },
    ];
    let nc_ref: &[NonCopy; 2] = (&non_copy[..]).try_into().expect("ref array");
    assert_eq!(nc_ref[0].label.as_str(), "x");
    assert_eq!(nc_ref[1].val, 2);
    let nc_mut: &mut [NonCopy; 2] = (&mut non_copy[..]).try_into().expect("mut ref array");
    nc_mut[1].val = 99;
    assert_eq!(non_copy[1].val, 99);
}

fn test_split_at_mut_loop_and_rebind() {
    let bases = [0usize, 4, 12, 16];
    let lens = [3usize, 5, 4, 2];
    let mut pool_bytes = vec![0u8; 20];
    let mut cursor = 0usize;
    let mut rest = pool_bytes.as_mut_slice();
    let mut slabs: Vec<(usize, &mut [u8])> = Vec::with_capacity(4);
    for (idx, (&base, &len)) in bases.iter().zip(lens.iter()).enumerate() {
        if len == 0 {
            continue;
        }
        let pad = base - cursor;
        let (_, after_pad) = rest.split_at_mut(pad);
        let (mine, tail) = after_pad.split_at_mut(len);
        rest = tail;
        cursor = base + len;
        slabs.push((idx, mine));
    }
    for (idx, slab) in slabs {
        for b in slab.iter_mut() {
            *b = (idx as u8) + 1;
        }
    }
    assert_eq!(&pool_bytes[0..4], &[1, 1, 1, 0]);
    assert_eq!(&pool_bytes[4..12], &[2, 2, 2, 2, 2, 0, 0, 0]);
    assert_eq!(&pool_bytes[12..16], &[3, 3, 3, 3]);
    assert_eq!(&pool_bytes[16..20], &[4, 4, 0, 0]);

    let mut a = [10u8, 20u8];
    let mut b = [30u8, 40u8];
    let mut r = &mut a[..];
    let (s, _) = r.split_at_mut(1);
    r = &mut b[..];
    r[0] = 31;
    s[0] = 11;
    assert_eq!(a[0], 11);
    assert_eq!(b[0], 31);
}

fn test_cast_signed_unsigned() {
    assert_eq!(0xffu8.cast_signed(), -1i8);
    assert_eq!((-1i8).cast_unsigned(), 0xffu8);
    assert_eq!(0xffff_ffffu32.cast_signed(), -1i32);
    assert_eq!((-42i32).cast_unsigned(), 0xffff_ffd6u32);
    assert_eq!(u64::MAX.cast_signed(), -1i64);
    assert_eq!((-1i64).cast_unsigned(), u64::MAX);
    assert_eq!(usize::MAX.cast_signed(), -1isize);
    assert_eq!((-1isize).cast_unsigned(), usize::MAX);
    assert_eq!(u128::MAX.cast_signed(), -1i128);
    assert_eq!((-1i128).cast_unsigned(), u128::MAX);
}

fn main() {
    test_copy_adt_slice_try_into();
    test_split_at_mut_loop_and_rebind();
    test_cast_signed_unsigned();
    println!("c55-selfhost-copy-try-into-and-borrowck-ok");
}
