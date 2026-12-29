// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="dyn_trait_ufcs"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/dyn_trait_ufcs"

trait Expected {
    fn describe(&self, n: u32) -> u32;
}

struct Count(u32);

impl Expected for Count {
    fn describe(&self, n: u32) -> u32 {
        self.0 + n
    }
}

trait Show {
    fn show(&self) -> u32;
}

impl Show for dyn Expected + '_ {
    fn show(&self) -> u32 {
        Expected::describe(self, 5)
    }
}

trait Parent {
    fn score(&self) -> u32;
}

trait Child: Parent {
    fn score(&self) -> u32;
}

struct Pair(u32);

impl Parent for Pair {
    fn score(&self) -> u32 {
        self.0 + 1
    }
}

impl Child for Pair {
    fn score(&self) -> u32 {
        self.0 + 2
    }
}

fn main() {
    let count = Count(37);
    let obj: &dyn Expected = &count;
    assert_eq!(obj.show(), 42);
    let count = Pair(40);
    let obj: &dyn Child = &count;
    assert_eq!(Parent::score(obj), 41);
    assert_eq!(Child::score(obj), 42);
}
