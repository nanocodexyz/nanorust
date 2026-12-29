// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="slice_split_at_mut_checked"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/slice_split_at_mut_checked"
// RUN: sed 's/update(buf: &mut /update(buf: \&/' "%t.dir/src/main.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | grep -F "cannot borrow through a shared reference as mutable"

fn update(buf: &mut [u32], mid: usize) -> bool {
    match buf.split_at_mut_checked(mid) {
        Some((lo, hi)) => {
            assert_eq!(lo.len(), 2);
            assert_eq!(hi.len(), 3);
            lo[1] += hi[0];
            hi[2] = lo[1] + 1;
            true
        }
        None => false,
    }
}

fn edges(buf: &mut [u32]) {
    let len = buf.len();
    let (a, b) = buf.split_at_mut_checked(0).unwrap();
    assert_eq!(a.len(), 0);
    assert_eq!(b.len(), len);
    let (a, b) = buf.split_at_mut_checked(len).unwrap();
    assert_eq!(a.len(), len);
    assert_eq!(b.len(), 0);
    assert!(buf.split_at_mut_checked(len + 1).is_none());
    assert!(buf.split_at_mut_checked(usize::MAX).is_none());
}

fn main() {
    let mut data = [1u32, 4, 8, 16, 32];
    assert!(update(&mut data, 2));
    assert!(!update(&mut data, 6));
    assert_eq!(data[0], 1);
    assert_eq!(data[1], 12);
    assert_eq!(data[2], 8);
    assert_eq!(data[3], 16);
    assert_eq!(data[4], 13);
    edges(&mut data);
    edges(&mut []);
    let mut units = [(); 3];
    let (a, b) = units.split_at_mut_checked(1).unwrap();
    assert_eq!(a.len(), 1);
    assert_eq!(b.len(), 2);
}
