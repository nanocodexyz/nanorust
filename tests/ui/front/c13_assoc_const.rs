// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c13_assoc_const"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c13_assoc_const" | %FileCheck "%s"

struct Circle {
    radius: f64,
}

impl Circle {
    const DEFAULT_RADIUS: f64 = 1.0;

    fn new(r: f64) -> Self {
        Circle { radius: r }
    }

    fn unit() -> Self {
        Circle { radius: Self::DEFAULT_RADIUS }
    }

    fn area(&self) -> f64 {
        std::f64::consts::PI * self.radius * self.radius
    }

    fn circumference(&self) -> f64 {
        2.0 * std::f64::consts::PI * self.radius
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Direction {
    North,
    South,
    East,
    West,
}

impl Direction {
    fn opposite(self) -> Direction {
        match self {
            Direction::North => Direction::South,
            Direction::South => Direction::North,
            Direction::East => Direction::West,
            Direction::West => Direction::East,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Direction::North => "N",
            Direction::South => "S",
            Direction::East => "E",
            Direction::West => "W",
        }
    }
}

fn reverse_string(s: &str) -> String {
    let mut chars: Vec<char> = Vec::new();
    for c in s.chars() {
        chars.push(c);
    }
    let mut result = String::new();
    let mut i = chars.len();
    while i > 0 {
        i -= 1;
        result.push(chars[i]);
    }
    result
}

fn count_chars(s: &str, target: char) -> usize {
    let mut count = 0;
    for c in s.chars() {
        if c == target {
            count += 1;
        }
    }
    count
}

fn main() {
    let c = Circle::new(2.0);
    let u = Circle::unit();
    println!("{:.2}", c.area());
    println!("{:.2}", u.area());
    println!("{:.2}", c.circumference());
    println!("{:.2}", Circle::DEFAULT_RADIUS);

    let d = Direction::North;
    println!("{}", d.name());
    println!("{}", d.opposite().name());
    println!("{}", Direction::East.opposite().name());

    let rev = reverse_string("hello");
    println!("{}", rev);

    let count = count_chars("mississippi", 's');
    println!("{}", count);
}

// CHECK: 12.57
// CHECK: 3.14
// CHECK: 12.57
// CHECK: 1
// CHECK: N
// CHECK: S
// CHECK: W
// CHECK: olleh
// CHECK: 4
