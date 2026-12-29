// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="boxed_slice_borrow_iter"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/boxed_slice_borrow_iter"

struct Slot(u32);

fn sum(slots: &Box<[Slot]>) -> u32 {
    let mut result = 0;
    for slot in slots {
        result += slot.0;
    }
    result
}

fn main() {
    let mut slots = vec![Slot(3), Slot(8)].into_boxed_slice();
    assert!(sum(&slots) == 11);
    for slot in &mut slots {
        slot.0 += 1;
    }
    assert!(sum(&slots) == 13);
    let empty: Box<[Slot]> = Vec::new().into_boxed_slice();
    assert!(sum(&empty) == 0);

    let units = vec![(); 5].into_boxed_slice();
    let mut count = 0;
    for _ in &units {
        count += 1;
    }
    assert!(count == 5);
}
