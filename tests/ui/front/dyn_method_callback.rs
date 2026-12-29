// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="dyn_method_callback"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/dyn_method_callback"
// RUN: sed 's/item.and_then(Lookup::number)/item.and_then(Other::number)/' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: echo 'trait Other { fn number(&self) -> Option<u32>; }' >> "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::lookup: Unsupported("trait impl for the instance not found"

trait Lookup {
    fn number(&self) -> Option<u32> {
        Some(17)
    }
    fn text(&self) -> Option<String> {
        None
    }
    fn reference(&self) -> Option<&u32>;
}

struct Entry(u32);

impl Lookup for Entry {
    fn number(&self) -> Option<u32> {
        Some(self.0)
    }
    fn text(&self) -> Option<String> {
        Some(String::from("entry"))
    }
    fn reference(&self) -> Option<&u32> {
        Some(&self.0)
    }
}

struct Empty;

impl Lookup for Empty {
    fn reference(&self) -> Option<&u32> {
        None
    }
}

fn lookup(item: Option<&dyn Lookup>) -> Option<u32> {
    item.and_then(Lookup::number)
}

fn label(item: Option<&dyn Lookup>) -> Option<String> {
    item.map_or_else(|| Some(String::from("absent")), Lookup::text)
}

fn borrow(item: Option<&dyn Lookup>) -> Option<&u32> {
    item.and_then(Lookup::reference)
}

fn main() {
    let entry = Entry(31);
    assert_eq!(lookup(Some(&entry)), Some(31));
    assert_eq!(lookup(Some(&Empty)), Some(17));
    assert_eq!(lookup(None), None);
    assert_eq!(label(Some(&entry)).unwrap(), "entry");
    assert!(label(Some(&Empty)).is_none());
    assert_eq!(label(None).unwrap(), "absent");
    assert_eq!(*borrow(Some(&entry)).unwrap(), 31);
    assert!(borrow(Some(&Empty)).is_none());
}
