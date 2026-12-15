// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c13_front_coverage"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c13_front_coverage" | %FileCheck "%s"

struct Wrapper<T> {
    value: T,
}

impl<T: Copy + std::fmt::Display> Wrapper<T> {
    fn new(v: T) -> Self {
        Wrapper { value: v }
    }

    fn get(&self) -> T {
        self.value
    }

    fn show(&self) -> String {
        format!("W({})", self.value)
    }
}

trait HasLen {
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

struct MyVec {
    items: Vec<i32>,
}

impl HasLen for MyVec {
    fn len(&self) -> usize {
        self.items.len()
    }
}

impl MyVec {
    fn sum(&self) -> i32 {
        let mut total = 0;
        for &v in self.items.iter() {
            total += v;
        }
        total
    }
}

fn apply_twice(f: fn(i32) -> i32, x: i32) -> i32 {
    f(f(x))
}

fn double(x: i32) -> i32 {
    x * 2
}

fn increment(x: i32) -> i32 {
    x + 1
}

fn first_or_zero(slice: &[i32]) -> i32 {
    if slice.is_empty() {
        0
    } else {
        slice[0]
    }
}

fn sum_first_two(slice: &[i32]) -> i32 {
    if slice.len() >= 2 {
        slice[0] + slice[1]
    } else if slice.len() == 1 {
        slice[0]
    } else {
        0
    }
}

fn main() {
    let w_int = Wrapper::new(42);
    println!("{}", w_int.get());
    println!("{}", w_int.show());

    let w_f64 = Wrapper::new(3.14_f64);
    println!("{}", w_f64.get());

    let mv = MyVec { items: vec![1, 2, 3, 4, 5] };
    println!("{}", mv.len());
    println!("{}", mv.is_empty());
    println!("{}", mv.sum());

    let empty_mv = MyVec { items: Vec::new() };
    println!("{}", empty_mv.is_empty());

    println!("{}", apply_twice(double, 3));
    println!("{}", apply_twice(increment, 10));

    let arr = [10, 20, 30];
    println!("{}", first_or_zero(&arr));
    println!("{}", first_or_zero(&[]));
    println!("{}", sum_first_two(&arr));
    println!("{}", sum_first_two(&[7]));
    println!("{}", sum_first_two(&[]));
}

// CHECK: 42
// CHECK: W(42)
// CHECK: 3.14
// CHECK: 5
// CHECK: false
// CHECK: 15
// CHECK: true
// CHECK: 12
// CHECK: 12
// CHECK: 10
// CHECK: 0
// CHECK: 30
// CHECK: 7
// CHECK: 0
