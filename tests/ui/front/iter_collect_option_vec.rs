// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="iter_collect_option_vec"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/iter_collect_option_vec"

use std::cell::Cell;

fn convert(units: impl Iterator<Item = u16>) -> Option<Vec<u8>> {
    let bytes = units.map(|u| u8::try_from(u).ok()).collect::<Option<Vec<u8>>>()?;
    Some(bytes)
}

struct Item<'a>(&'a Cell<u32>);

impl Drop for Item<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

fn collect_items<'a>(items: impl Iterator<Item = Option<Item<'a>>>) -> Option<Vec<Item<'a>>> {
    items.collect()
}

fn main() {
    assert!(convert(std::iter::empty()).unwrap().is_empty());
    let bytes = convert([0u16, 5, 255].into_iter()).unwrap();
    assert_eq!(bytes.len(), 3);
    assert_eq!(bytes[0], 0);
    assert_eq!(bytes[1], 5);
    assert_eq!(bytes[2], 255);
    assert!(convert([256u16, 1].into_iter()).is_none());
    let visits = Cell::new(0);
    let drops = Cell::new(0);
    let result = collect_items((0..4).map(|i| {
        visits.set(visits.get() + 1);
        if i == 2 { None } else { Some(Item(&drops)) }
    }));
    assert!(result.is_none());
    assert_eq!(visits.get(), 3);
    assert_eq!(drops.get(), 2);
}
