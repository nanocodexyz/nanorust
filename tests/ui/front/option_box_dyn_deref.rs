// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="option_box_dyn_deref"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/option_box_dyn_deref"

trait Forward: Send + Sync {
    fn call(&self) -> u64;
}

struct Local(u64);
struct Remote(u64);

impl Forward for Local {
    fn call(&self) -> u64 {
        self.0 + 1
    }
}

impl Forward for Remote {
    fn call(&self) -> u64 {
        self.0 * 2
    }
}

fn select(item: &Option<Box<dyn Forward>>) -> Option<&dyn Forward> {
    item.as_deref()
}

fn main() {
    let local: Box<dyn Forward> = Box::new(Local(13));
    let remote: Box<dyn Forward> = Box::new(Remote(21));
    let entries = vec![Some(local), None, Some(remote)];
    assert!(select(&entries[1]).is_none());
    assert!(select(&entries[0]).unwrap().call() == 14);
    assert!(select(&entries[2]).unwrap().call() == 42);
    assert!(select(&entries[0]).unwrap().call() == 14);
}
