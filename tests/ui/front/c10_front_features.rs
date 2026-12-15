// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c10_front_features"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c10_front_features" | %FileCheck "%s"

fn sum_slice(values: &[i32]) -> i32 {
    let mut total = 0i32;
    let mut idx = 0;
    while idx < values.len() {
        total += values[idx];
        idx += 1;
    }
    total
}

fn count_positive(values: &[i32]) -> usize {
    let mut count = 0usize;
    for &v in values.iter() {
        if v > 0 {
            count += 1;
        }
    }
    count
}

struct Pair {
    first: i32,
    second: i32,
}

impl Pair {
    fn new(a: i32, b: i32) -> Pair {
        Pair { first: a, second: b }
    }

    fn sum(&self) -> i32 {
        self.first + self.second
    }

    fn max(&self) -> i32 {
        if self.first >= self.second {
            self.first
        } else {
            self.second
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Circle(i32),
    Rectangle(i32, i32),
    Triangle,
}

fn area(shape: Shape) -> i32 {
    match shape {
        Shape::Circle(r) => r * r * 3,
        Shape::Rectangle(w, h) => w * h,
        Shape::Triangle => 6,
    }
}

fn describe_shape(shape: Shape) -> &'static str {
    match shape {
        Shape::Circle(_) => "circle",
        Shape::Rectangle(_, _) => "rect",
        Shape::Triangle => "tri",
    }
}

fn apply_twice(val: i32, f: fn(i32) -> i32) -> i32 {
    f(f(val))
}

fn double(x: i32) -> i32 {
    x * 2
}

fn triple(x: i32) -> i32 {
    x * 3
}

fn fibonacci(n: u32) -> u64 {
    if n <= 1 {
        return n as u64;
    }
    let mut prev = 0u64;
    let mut curr = 1u64;
    let mut i = 2u32;
    while i <= n {
        let next = prev + curr;
        prev = curr;
        curr = next;
        i += 1;
    }
    curr
}

fn reverse_vec(input: &[i32]) -> Vec<i32> {
    let mut result = Vec::new();
    let mut idx = input.len();
    while idx > 0 {
        idx -= 1;
        result.push(input[idx]);
    }
    result
}

fn string_ops() -> String {
    let mut s = String::from("hello");
    s.push(' ');
    s.push_str("world");
    s
}

fn tuple_unpack() -> (i32, i32, i32) {
    let t = (10, 20, 30);
    let (a, b, c) = t;
    (a + 1, b + 2, c + 3)
}

fn main() {
    let arr = [1, 2, 3, 4, 5];
    let s = sum_slice(&arr);
    println!("{}", s);

    let mixed = [-1, 2, -3, 4, 5];
    let pos = count_positive(&mixed);
    println!("{}", pos);

    let p = Pair::new(7, 13);
    println!("{} {}", p.sum(), p.max());

    let shapes = [Shape::Circle(5), Shape::Rectangle(3, 4), Shape::Triangle];
    for shape in &shapes {
        println!("{} {}", describe_shape(*shape), area(*shape));
    }

    let d = apply_twice(3, double);
    let t = apply_twice(2, triple);
    println!("{} {}", d, t);

    let fib10 = fibonacci(10);
    println!("{}", fib10);

    let rev = reverse_vec(&[10, 20, 30]);
    println!("{} {} {}", rev[0], rev[1], rev[2]);

    let greeting = string_ops();
    println!("{}", greeting);

    let (x, y, z) = tuple_unpack();
    println!("{} {} {}", x, y, z);
}

// CHECK: 15
// CHECK: 3
// CHECK: 20 13
// CHECK: circle 75
// CHECK: rect 12
// CHECK: tri 6
// CHECK: 12 18
// CHECK: 55
// CHECK: 30 20 10
// CHECK: hello world
// CHECK: 11 22 33
