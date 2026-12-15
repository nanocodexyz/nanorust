// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c26_cold_front_x86_stdlib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c26_cold_front_x86_stdlib"

use std::cell::Cell;
use std::fmt;
use std::iter::repeat_n;
use std::mem::discriminant;

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Width {
    W8,
    W16,
    W32,
    W64,
}

#[derive(Copy, Clone, PartialEq)]
struct MaybeRank(Option<i32>);

impl PartialOrd for MaybeRank {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        match (self.0, other.0) {
            (Some(a), Some(b)) => a.partial_cmp(&b),
            _ => None,
        }
    }
}

struct Tracked<'a> {
    key: i32,
    id: i32,
    drops: &'a Cell<usize>,
}

impl<'a> Tracked<'a> {
    fn new(key: i32, id: i32, drops: &'a Cell<usize>) -> Self {
        Self { key, id, drops }
    }
}

impl<'a> Clone for Tracked<'a> {
    fn clone(&self) -> Self {
        Self {
            key: self.key,
            id: self.id + 100,
            drops: self.drops,
        }
    }
}

impl<'a> PartialEq for Tracked<'a> {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl<'a> Eq for Tracked<'a> {}

impl<'a> PartialOrd for Tracked<'a> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<'a> Ord for Tracked<'a> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key.cmp(&other.key)
    }
}

impl<'a> Drop for Tracked<'a> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1);
    }
}

enum Inst {
    Nop,
    Add(u32, u32),
    Mov(Width, i64),
}

impl fmt::Display for Inst {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Inst::Nop => write!(f, "nop"),
            Inst::Add(a, b) => write!(f, "add r{a}, r{b}"),
            Inst::Mov(w, imm) => {
                let sz = match w {
                    Width::W8 => 8,
                    Width::W16 => 16,
                    Width::W32 => 32,
                    Width::W64 => 64,
                };
                write!(f, "mov{sz} {imm}")
            }
        }
    }
}

#[repr(i32)]
enum CustomDiscr {
    Alpha = 10,
    Beta = -5,
    Gamma = 42,
}

enum SingleVar {
    Only(u32),
}

struct PlainStruct(u32);

struct Mirror {
    value: i32,
}

fn test_ord_and_partial_ord() {
    assert!(Width::W8 < Width::W16);
    assert!(Width::W16 <= Width::W16);
    assert!(Width::W64 > Width::W32);
    assert!(Width::W32 >= Width::W32);
    assert!(!(Width::W64 < Width::W8));
    assert!(!(Width::W8 > Width::W64));

    assert_eq!(Width::W8.max(Width::W32), Width::W32);
    assert_eq!(Width::W64.max(Width::W16), Width::W64);
    assert_eq!(Width::W8.min(Width::W32), Width::W8);
    assert_eq!(Width::W64.min(Width::W16), Width::W16);
    assert_eq!(Width::W8.clamp(Width::W16, Width::W32), Width::W16);
    assert_eq!(Width::W64.clamp(Width::W16, Width::W32), Width::W32);
    assert_eq!(Width::W16.clamp(Width::W16, Width::W32), Width::W16);

    let a = MaybeRank(Some(1));
    let b = MaybeRank(Some(5));
    let n = MaybeRank(None);
    assert!(a < b);
    assert!(a <= b);
    assert!(b > a);
    assert!(b >= a);
    assert!(!(a < n));
    assert!(!(a <= n));
    assert!(!(a > n));
    assert!(!(a >= n));
    assert!(!(n < n));

    let drops = Cell::new(0usize);
    {
        let winner = Tracked::new(5, 1, &drops).max(Tracked::new(5, 2, &drops));
        assert_eq!(winner.id, 2);
        assert_eq!(drops.get(), 1);
    }
    assert_eq!(drops.get(), 2);
    {
        let winner = Tracked::new(5, 1, &drops).min(Tracked::new(5, 2, &drops));
        assert_eq!(winner.id, 1);
        assert_eq!(drops.get(), 3);
    }
    assert_eq!(drops.get(), 4);
    {
        let c = Tracked::new(10, 1, &drops).clamp(Tracked::new(2, 2, &drops), Tracked::new(8, 3, &drops));
        assert_eq!(c.id, 3);
        assert_eq!(drops.get(), 6);
    }
    assert_eq!(drops.get(), 7);
}

fn test_range_inclusive() {
    let mut v1 = Vec::new();
    for x in 2u32..=5u32 {
        v1.push(x);
    }
    assert_eq!(v1, vec![2, 3, 4, 5]);

    let mut v2 = Vec::new();
    for x in (1usize..=4usize).rev() {
        v2.push(x);
    }
    assert_eq!(v2, vec![4, 3, 2, 1]);

    let mut empty = Vec::new();
    for x in 5usize..=3usize {
        empty.push(x);
    }
    assert!(empty.is_empty());

    let mut single = Vec::new();
    for x in (7usize..=7usize).rev() {
        single.push(x);
    }
    assert_eq!(single, vec![7]);

    let mut hi_u8 = Vec::new();
    for x in 254u8..=255u8 {
        hi_u8.push(x);
    }
    assert_eq!(hi_u8, vec![254, 255]);

    let mut lo_u8 = Vec::new();
    for x in (0u8..=2u8).rev() {
        lo_u8.push(x);
    }
    assert_eq!(lo_u8, vec![2, 1, 0]);

    let mut hi_i8 = Vec::new();
    for x in 126i8..=127i8 {
        hi_i8.push(x);
    }
    assert_eq!(hi_i8, vec![126, 127]);

    let mut lo_i8 = Vec::new();
    for x in (i8::MIN..=(i8::MIN + 1)).rev() {
        lo_i8.push(x);
    }
    assert_eq!(lo_i8, vec![-127, -128]);
}

fn test_vec_clone_from() {
    let mut dst = vec![10u32, 20, 30, 40];
    dst.reserve(32);
    let old_cap = dst.capacity();
    let src = vec![1u32, 2];
    dst.clone_from(&src);
    assert_eq!(dst, vec![1, 2]);
    assert_eq!(dst.capacity(), old_cap);

    let big = vec![7u32; 40];
    dst.clone_from(&big);
    assert_eq!(dst.len(), 40);
    assert_eq!(dst[0], 7);
    assert_eq!(dst[39], 7);

    let empty: Vec<u32> = Vec::new();
    dst.clone_from(&empty);
    assert!(dst.is_empty());

    let drops = Cell::new(0usize);
    {
        let mut a = vec![Tracked::new(1, 1, &drops), Tracked::new(2, 2, &drops), Tracked::new(3, 3, &drops)];
        let b = vec![Tracked::new(9, 10, &drops)];
        a.clone_from(&b);
        assert_eq!(drops.get(), 3);
        assert_eq!(a.len(), 1);
        assert_eq!(a[0].key, 9);
        assert_eq!(a[0].id, 110);
    }
    assert_eq!(drops.get(), 5);
}

fn test_repeat_n() {
    let mut code = vec![0x55u8];
    code.extend(repeat_n(0x90u8, 4));
    assert_eq!(code, vec![0x55, 0x90, 0x90, 0x90, 0x90]);

    let mut z = Vec::new();
    z.extend(repeat_n(0xCCu8, 0));
    assert!(z.is_empty());

    let drops = Cell::new(0usize);
    {
        let mut it = repeat_n(Tracked::new(7, 1, &drops), 0);
        assert!(it.next().is_none());
        assert_eq!(drops.get(), 1);
    }
    {
        let mut it = repeat_n(Tracked::new(7, 1, &drops), 3);
        let a = it.next().unwrap();
        let b = it.next().unwrap();
        let c = it.next().unwrap();
        assert!(it.next().is_none());
        assert_eq!(a.id, 101);
        assert_eq!(b.id, 101);
        assert_eq!(c.id, 1);
    }
    assert_eq!(drops.get(), 4);
}

fn test_chunks_and_enumerate() {
    let bytes = [1u8, 2, 3, 4, 5, 6, 7];
    let mut seen = Vec::new();
    for (idx, chunk) in bytes.chunks(3).enumerate() {
        seen.push((idx, chunk.to_vec()));
    }
    assert_eq!(seen.len(), 3);
    assert_eq!(seen[0].0, 0);
    assert_eq!(seen[0].1, vec![1, 2, 3]);
    assert_eq!(seen[1].0, 1);
    assert_eq!(seen[1].1, vec![4, 5, 6]);
    assert_eq!(seen[2].0, 2);
    assert_eq!(seen[2].1, vec![7]);

    let rev_chunks: Vec<Vec<u8>> = bytes.chunks(3).rev().map(|c| c.to_vec()).collect();
    assert_eq!(rev_chunks, vec![vec![7], vec![4, 5, 6], vec![1, 2, 3]]);

    let empty: [u8; 0] = [];
    let empty_chunks: Vec<&[u8]> = empty.chunks(2).collect();
    assert!(empty_chunks.is_empty());
}

fn test_peekable() {
    let data = [10i32, 20, 30];
    let mut it = data.iter().peekable();
    assert_eq!(it.peek(), Some(&&10));
    assert_eq!(it.peek(), Some(&&10));
    assert_eq!(it.next(), Some(&10));
    assert_eq!(it.peek(), Some(&&20));
    assert_eq!(it.next(), Some(&20));
    assert_eq!(it.next(), Some(&30));
    assert_eq!(it.peek(), None);
    assert_eq!(it.peek(), None);
    assert_eq!(it.next(), None);

    let mut owned = vec![1i32, 2].into_iter().peekable();
    if let Some(p) = owned.peek_mut() {
        *p = 99;
    }
    assert_eq!(owned.next(), Some(99));
    assert_eq!(owned.next(), Some(2));
    assert_eq!(owned.next(), None);
}

fn test_discriminant() {
    let i0 = Inst::Nop;
    let i1 = Inst::Add(1, 2);
    let i2 = Inst::Add(9, 8);
    let i3 = Inst::Mov(Width::W64, -1);
    assert!(discriminant(&i1) == discriminant(&i2));
    assert!(discriminant(&i0) != discriminant(&i1));
    assert!(discriminant(&i1) != discriminant(&i3));

    let n1 = 1u32;
    let n2 = 999u32;
    let o1: Option<&u32> = Some(&n1);
    let o2: Option<&u32> = Some(&n2);
    let o0: Option<&u32> = None;
    assert!(discriminant(&o1) == discriminant(&o2));
    assert!(discriminant(&o1) != discriminant(&o0));

    let c1 = CustomDiscr::Alpha;
    let c2 = CustomDiscr::Beta;
    let c3 = CustomDiscr::Gamma;
    assert!(discriminant(&c1) != discriminant(&c2));
    assert!(discriminant(&c2) != discriminant(&c3));
    assert!(discriminant(&c1) == discriminant(&CustomDiscr::Alpha));

    let s1 = SingleVar::Only(1);
    let s2 = SingleVar::Only(2);
    assert!(discriminant(&s1) == discriminant(&s2));

    let p1 = PlainStruct(1);
    let p2 = PlainStruct(2);
    assert!(discriminant(&p1) == discriminant(&p2));
}

fn test_split_whitespace_join_and_to_string() {
    let s = "  hello\t\nworld\r  foo  ";
    let words: Vec<&str> = s.split_whitespace().collect();
    assert_eq!(words, vec!["hello", "world", "foo"]);
    assert_eq!(words.join(", "), "hello, world, foo");
    assert_eq!(words.join(""), "helloworldfoo");

    let uni = "\u{00A0}alpha\u{3000}βγδ\u{2003}end\u{00A0}";
    let uwords: Vec<&str> = uni.split_whitespace().collect();
    assert_eq!(uwords, vec!["alpha", "βγδ", "end"]);

    let ws0: Vec<&str> = "   \t\n  ".split_whitespace().collect();
    let ws1: Vec<&str> = "".split_whitespace().collect();
    assert!(ws0.is_empty());
    assert!(ws1.is_empty());

    let insts = [
        Inst::Nop.to_string(),
        Inst::Add(3, 4).to_string(),
        Inst::Mov(Width::W64, -7).to_string(),
    ];
    assert_eq!(insts[0], "nop");
    assert_eq!(insts[1], "add r3, r4");
    assert_eq!(insts[2], "mov64 -7");
    assert_eq!(insts.join("; "), "nop; add r3, r4; mov64 -7");

    let empty_strs: [&str; 0] = [];
    assert_eq!(empty_strs.join(","), "");
}

fn test_rotate_and_copy_within() {
    let mut nums = [1u32, 2, 3, 4, 5];
    nums.rotate_right(2);
    assert_eq!(nums, [4, 5, 1, 2, 3]);
    nums.rotate_left(2);
    assert_eq!(nums, [1, 2, 3, 4, 5]);
    nums.rotate_right(0);
    assert_eq!(nums, [1, 2, 3, 4, 5]);
    nums.rotate_right(5);
    assert_eq!(nums, [1, 2, 3, 4, 5]);

    let mut strs = [String::from("a"), String::from("b"), String::from("c"), String::from("d")];
    strs.rotate_right(1);
    assert_eq!(strs.join(""), "dabc");
    strs.rotate_left(2);
    assert_eq!(strs.join(""), "bcda");

    let mut buf = [10u32, 20, 30, 40, 50, 60];
    buf.copy_within(1usize..4usize, 2);
    assert_eq!(buf, [10, 20, 20, 30, 40, 60]);
    buf.copy_within(2usize..5usize, 0);
    assert_eq!(buf, [20, 30, 40, 30, 40, 60]);
    buf.copy_within(4usize..=5usize, 1);
    assert_eq!(buf, [20, 40, 60, 30, 40, 60]);
}

fn test_option_as_deref() {
    let mut m = Mirror { value: 41 };
    let mut opt: Option<&mut Mirror> = Some(&mut m);
    assert_eq!(opt.as_deref().map(|x| x.value), Some(41));
    if let Some(mr) = opt.as_deref_mut() {
        mr.value += 1;
    }
    assert_eq!(opt.as_deref().map(|x| x.value), Some(42));

    let none_opt: Option<&mut Mirror> = None;
    assert!(none_opt.as_deref().is_none());

    let shared = Mirror { value: 7 };
    let sopt: Option<&Mirror> = Some(&shared);
    assert_eq!(sopt.as_deref().map(|x| x.value), Some(7));
}

fn main() {
    test_ord_and_partial_ord();
    test_range_inclusive();
    test_vec_clone_from();
    test_repeat_n();
    test_chunks_and_enumerate();
    test_peekable();
    test_discriminant();
    test_split_whitespace_join_and_to_string();
    test_rotate_and_copy_within();
    test_option_as_deref();
    println!("x86-stdlib-ok");
}
