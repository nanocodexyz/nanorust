// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="c56_w14_cme_schema"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/c56_w14_cme_schema" | %FileCheck "%s" --match-full-lines
// CHECK: weak new
// CHECK-NEXT: arc slice
// CHECK-NEXT: arc slice empty
// CHECK-NEXT: rc weak new
// CHECK-NEXT: utf16 bmp
// CHECK-NEXT: utf16 pair
// CHECK-NEXT: utf16 unpaired
// CHECK-NEXT: borrow get

use std::borrow::Borrow;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::{Arc, Weak};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct MyKey(String);

impl Borrow<str> for MyKey {
    fn borrow(&self) -> &str {
        &self.0
    }
}

fn main() {
    let weak: Weak<String> = Weak::new();
    assert!(weak.upgrade().is_none());
    assert_eq!(weak.strong_count(), 0);
    let copy = weak.clone();
    drop(weak);
    assert!(copy.upgrade().is_none());
    drop(copy);
    println!("weak new");

    let items: Vec<Arc<i32>> = (1..=4).map(Arc::new).collect();
    let shared: Arc<[Arc<i32>]> = items.iter().cloned().collect();
    assert_eq!(shared.len(), 4);
    assert_eq!(shared.iter().map(|v| **v).sum::<i32>(), 10);
    assert_eq!(Arc::strong_count(&items[0]), 2);
    drop(shared);
    assert_eq!(Arc::strong_count(&items[0]), 1);
    let plain: Arc<[u64]> = (0..5u64).map(|v| v * v).collect();
    assert_eq!(&plain[..], &[0, 1, 4, 9, 16]);
    println!("arc slice");
    let empty: Arc<[i32]> = std::iter::empty::<i32>().collect();
    assert_eq!(empty.len(), 0);
    println!("arc slice empty");

    let rc_weak: std::rc::Weak<i32> = std::rc::Weak::new();
    assert!(rc_weak.upgrade().is_none());
    let rc = Rc::new(7);
    let rc_down = Rc::downgrade(&rc);
    assert_eq!(rc_down.upgrade().map(|v| *v), Some(7));
    println!("rc weak new");

    let bmp: Vec<Result<char, u16>> = char::decode_utf16([0x0041u16, 0x00e9]).map(|r| r.map_err(|e| e.unpaired_surrogate())).collect();
    assert_eq!(bmp, vec![Ok('A'), Ok('\u{e9}')]);
    println!("utf16 bmp");

    let pair: Vec<Result<char, u16>> = char::decode_utf16([0xd83du16, 0xde00]).map(|r| r.map_err(|e| e.unpaired_surrogate())).collect();
    assert_eq!(pair, vec![Ok('\u{1f600}')]);
    println!("utf16 pair");

    let lone: Vec<Result<char, u16>> = char::decode_utf16([0xd800u16, 0x0042]).map(|r| r.map_err(|e| e.unpaired_surrogate())).collect();
    assert_eq!(lone, vec![Err(0xd800), Ok('B')]);
    println!("utf16 unpaired");

    let mut map: HashMap<MyKey, i32> = HashMap::new();
    map.insert(MyKey("alpha".to_string()), 1);
    map.insert(MyKey("beta".to_string()), 2);
    assert_eq!(map.get("alpha"), Some(&1));
    assert_eq!(map.get("beta"), Some(&2));
    assert_eq!(map.get("gamma"), None);
    assert!(map.contains_key("alpha"));
    println!("borrow get");
}
