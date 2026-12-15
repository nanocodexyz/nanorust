// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c13_generics"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c13_generics" | %FileCheck "%s"

fn max_of<T: PartialOrd>(a: T, b: T) -> T {
    if a >= b { a } else { b }
}

fn min_of<T: PartialOrd>(a: T, b: T) -> T {
    if a <= b { a } else { b }
}

fn clamp<T: PartialOrd>(value: T, lo: T, hi: T) -> T {
    if value < lo {
        lo
    } else if value > hi {
        hi
    } else {
        value
    }
}

struct Stack<T> {
    items: Vec<T>,
}

impl<T> Stack<T> {
    fn new() -> Self {
        Stack { items: Vec::new() }
    }

    fn push(&mut self, item: T) {
        self.items.push(item);
    }

    fn pop(&mut self) -> Option<T> {
        self.items.pop()
    }

    fn len(&self) -> usize {
        self.items.len()
    }

    fn is_empty(&self) -> bool {
        self.items.is_empty()
    }
}

impl<T: std::fmt::Display> Stack<T> {
    fn peek_display(&self) -> String {
        if self.items.is_empty() {
            String::from("empty")
        } else {
            format!("top={}", self.items[self.items.len() - 1])
        }
    }
}

fn sum_vec(v: &[i64]) -> i64 {
    let mut s = 0i64;
    for &item in v.iter() {
        s += item;
    }
    s
}

fn main() {
    println!("{}", max_of(3, 7));
    println!("{}", max_of(-1i32, -5));
    println!("{}", min_of(3, 7));
    println!("{}", clamp(15, 0, 10));
    println!("{}", clamp(-5, 0, 10));
    println!("{}", clamp(5, 0, 10));

    let mut stack: Stack<i32> = Stack::new();
    println!("{}", stack.is_empty());
    stack.push(10);
    stack.push(20);
    stack.push(30);
    println!("{}", stack.len());
    println!("{}", stack.peek_display());
    let top = stack.pop();
    match top {
        Some(v) => println!("popped {}", v),
        None => println!("empty"),
    }
    println!("{}", stack.len());

    let nums = vec![1i64, 2, 3, 4, 5, 6, 7, 8, 9, 10];
    println!("{}", sum_vec(&nums));
}

// CHECK: 7
// CHECK: -1
// CHECK: 3
// CHECK: 10
// CHECK: 0
// CHECK: 5
// CHECK: true
// CHECK: 3
// CHECK: top=30
// CHECK: popped 30
// CHECK: 2
// CHECK: 55
