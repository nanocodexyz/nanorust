// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c12_trait_default_method"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c12_trait_default_method" | %FileCheck "%s"

trait Greet {
    fn name(&self) -> &str;
    fn greeting(&self) -> String {
        let mut s = String::from("Hello, ");
        s.push_str(self.name());
        s.push('!');
        s
    }
}

struct Alice;
struct Bob;

impl Greet for Alice {
    fn name(&self) -> &str { "Alice" }
}

impl Greet for Bob {
    fn name(&self) -> &str { "Bob" }
    fn greeting(&self) -> String {
        let mut s = String::from("Hey ");
        s.push_str(self.name());
        s
    }
}

trait Describable {
    fn describe(&self) -> String;
    fn short(&self) -> String {
        let d = self.describe();
        if d.len() > 10 {
            let mut s = String::new();
            for (i, c) in d.chars().enumerate() {
                if i >= 10 { break; }
                s.push(c);
            }
            s
        } else {
            d
        }
    }
}

struct Item {
    label: String,
}

impl Describable for Item {
    fn describe(&self) -> String {
        self.label.clone()
    }
}

trait Summable {
    fn value(&self) -> i64;
    fn doubled(&self) -> i64 {
        self.value() * 2
    }
    fn offset(&self, n: i64) -> i64 {
        self.value() + n
    }
}

struct Num(i64);

impl Summable for Num {
    fn value(&self) -> i64 { self.0 }
}

trait HasDefault {
    fn provided() -> i32 {
        42
    }
}

struct Unit;
impl HasDefault for Unit {}

fn print_greet<T: Greet>(g: &T) {
    println!("{}", g.greeting());
}

fn main() {
    let a = Alice;
    let b = Bob;
    print_greet(&a);
    print_greet(&b);

    let short_item = Item { label: String::from("short") };
    let long_item = Item { label: String::from("a very long description indeed") };
    println!("{}", short_item.short());
    println!("{}", long_item.short());

    let n = Num(21);
    println!("{}", n.doubled());
    println!("{}", n.offset(100));

    println!("{}", Unit::provided());
}

// CHECK: Hello, Alice!
// CHECK: Hey Bob
// CHECK: short
// CHECK: a very lon
// CHECK: 42
// CHECK: 121
// CHECK: 42
