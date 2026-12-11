// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "c9_front_language_coverage"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: printf 'pub fn bonus(x: i32) -> i32 { x + 7 }\n' > "%t.dir/crate/src/helper_extra.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c9_front_language_coverage" | %FileCheck "%s" --check-prefix=BEFORE
// RUN: python3 -c "p='%t.dir/crate/src/main.rs'; s=open(p).read(); open(p,'w').write(s.replace('base + 10', 'base + 25'))"
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_FASTPATH_TRACE=1 "$bin_dir/nanorust" build 2>&1' _ %nanorust-ir "%t.dir" | %FileCheck "%s" --check-prefix=FASTPATH
// RUN: "%t.dir/crate/target/debug/c9_front_language_coverage" | %FileCheck "%s" --check-prefix=AFTER

#[path = "helper_extra.rs"]
mod extra;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tag {
    Alpha,
    Beta,
    Gamma,
}

struct Inner {
    label: String,
    code: i32,
}

struct Outer {
    inner: Inner,
    items: Vec<i32>,
}

fn check_local_use_drop(flag: &std::sync::atomic::AtomicBool) -> i32 {
    use std::sync::atomic::Ordering;
    struct Guard<'a> {
        flag: &'a std::sync::atomic::AtomicBool,
    }
    impl Drop for Guard<'_> {
        fn drop(&mut self) {
            self.flag.store(true, Ordering::Release);
        }
    }
    let _guard = Guard { flag };
    extra::bonus(3)
}

fn classify_with_cfg(t: Tag) -> i32 {
    match t {
        #[cfg(target_pointer_width = "64")]
        Tag::Alpha => 100,
        #[cfg(target_pointer_width = "16")]
        Tag::Alpha => 999,
        #[allow(unreachable_patterns)]
        Tag::Beta => 200,
        _ => 300,
    }
}

fn move_nested_fields(o: Outer) -> (String, usize, i32) {
    let label = o.inner.label;
    let len = o.items.len();
    let code = o.inner.code;
    (label, len, code)
}

fn dedup_tags(input: &[(Tag, i32)]) -> usize {
    let mut entries = Vec::new();
    for (tag, val) in input {
        if !entries.iter().any(|(seen, _)| seen == tag) {
            entries.push((*tag, *val));
        }
    }
    entries.len()
}

fn compute(base: i32) -> i32 {
    base + 10
}

fn main() {
    let flag = std::sync::atomic::AtomicBool::new(false);
    let b = check_local_use_drop(&flag);
    let c = classify_with_cfg(Tag::Alpha) + classify_with_cfg(Tag::Beta);
    let (label, len, code) = move_nested_fields(Outer {
        inner: Inner {
            label: String::from("ok"),
            code: 4,
        },
        items: vec![1, 2, 3],
    });
    let uniq = dedup_tags(&[(Tag::Alpha, 1), (Tag::Beta, 2), (Tag::Alpha, 3)]);
    let total = compute(b + c + len as i32 + code + uniq as i32);
    println!("{} {} {}", flag.load(std::sync::atomic::Ordering::Acquire), label, total);
}

// BEFORE: true ok 329
// FASTPATH: rebuilt without cargo
// AFTER: true ok 344
