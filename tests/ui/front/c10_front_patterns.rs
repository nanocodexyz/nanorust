// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c10_front_patterns"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c10_front_patterns" | %FileCheck "%s"

#[derive(Clone, Copy, PartialEq, Eq)]
enum Color {
    Red,
    Green,
    Blue,
    Custom(u8, u8, u8),
}

fn color_name(c: Color) -> &'static str {
    match c {
        Color::Red => "red",
        Color::Green => "green",
        Color::Blue => "blue",
        Color::Custom(_, _, _) => "custom",
    }
}

fn color_sum(c: Color) -> u32 {
    match c {
        Color::Red => 255,
        Color::Green => 255 + 256,
        Color::Blue => 255 + 512,
        Color::Custom(r, g, b) => r as u32 + g as u32 + b as u32,
    }
}

struct Point {
    x: i32,
    y: i32,
}

impl Point {
    fn distance_squared(&self) -> i32 {
        self.x * self.x + self.y * self.y
    }
}

struct Bounds {
    min: Point,
    max: Point,
}

impl Bounds {
    fn width(&self) -> i32 {
        self.max.x - self.min.x
    }

    fn height(&self) -> i32 {
        self.max.y - self.min.y
    }

    fn area(&self) -> i32 {
        self.width() * self.height()
    }
}

fn classify_number(n: i32) -> &'static str {
    match n {
        0 => "zero",
        1..=9 => "small",
        10..=99 => "medium",
        100..=999 => "large",
        _ => "huge",
    }
}

fn pattern_binding(n: i32) -> i32 {
    match n {
        x if x < 0 => -x,
        0 => 0,
        x => x * 2,
    }
}

fn vec_operations() -> (usize, i32) {
    let mut v = Vec::new();
    for i in 0..10 {
        v.push(i * i);
    }
    let total: i32 = {
        let mut s = 0;
        for &x in v.iter() {
            s += x;
        }
        s
    };
    (v.len(), total)
}

fn string_building() -> String {
    let parts = ["alpha", "beta", "gamma"];
    let mut result = String::new();
    let mut first = true;
    for part in &parts {
        if !first {
            result.push(',');
        }
        result.push_str(part);
        first = false;
    }
    result
}

fn nested_match(a: i32, b: i32) -> &'static str {
    match a {
        0 => match b {
            0 => "both zero",
            _ => "a zero",
        },
        _ => match b {
            0 => "b zero",
            _ => "neither zero",
        },
    }
}

fn main() {
    let colors = [Color::Red, Color::Green, Color::Blue, Color::Custom(10, 20, 30)];
    for c in &colors {
        println!("{} {}", color_name(*c), color_sum(*c));
    }

    let p = Point { x: 3, y: 4 };
    println!("{}", p.distance_squared());

    let b = Bounds {
        min: Point { x: 1, y: 2 },
        max: Point { x: 11, y: 7 },
    };
    println!("{} {} {}", b.width(), b.height(), b.area());

    let nums = [-5, 0, 5, 50, 500, 5000];
    for &n in &nums {
        println!("{}", classify_number(n));
    }

    let pats = [-3, 0, 7];
    for &n in &pats {
        println!("{}", pattern_binding(n));
    }

    let (len, total) = vec_operations();
    println!("{} {}", len, total);

    let joined = string_building();
    println!("{}", joined);

    println!("{}", nested_match(0, 0));
    println!("{}", nested_match(0, 1));
    println!("{}", nested_match(1, 0));
    println!("{}", nested_match(1, 1));
}

// CHECK: red 255
// CHECK: green 511
// CHECK: blue 767
// CHECK: custom 60
// CHECK: 25
// CHECK: 10 5 50
// CHECK: huge
// CHECK: zero
// CHECK: small
// CHECK: medium
// CHECK: large
// CHECK: huge
// CHECK: 3
// CHECK: 0
// CHECK: 14
// CHECK: 10 285
// CHECK: alpha,beta,gamma
// CHECK: both zero
// CHECK: a zero
// CHECK: b zero
// CHECK: neither zero
