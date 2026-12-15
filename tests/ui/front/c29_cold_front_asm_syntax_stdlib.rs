// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c29_cold_front_asm_syntax_stdlib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c29_cold_front_asm_syntax_stdlib"

use std::borrow::Cow;
use std::fmt::Write;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);

#[derive(Clone, PartialEq, Eq)]
struct Tracked(u32);

impl Drop for Tracked {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::Relaxed);
    }
}

fn test_vec_deque() {
    let mut dq: VecDeque<usize> = VecDeque::new();
    assert!(dq.is_empty());
    assert_eq!(dq.len(), 0);
    assert!(dq.front().is_none());
    assert!(dq.back().is_none());
    assert!(dq.pop_front().is_none());
    assert!(dq.pop_back().is_none());

    dq.push_back(10);
    dq.push_back(20);
    dq.push_front(5);
    dq.push_front(1);
    assert!(!dq.is_empty());
    assert_eq!(dq.len(), 4);
    assert_eq!(*dq.front().unwrap(), 1);
    assert_eq!(*dq.back().unwrap(), 20);
    assert_eq!(dq[0], 1);
    assert_eq!(dq[1], 5);
    assert_eq!(dq[2], 10);
    assert_eq!(dq[3], 20);

    *dq.front_mut().unwrap() = 2;
    *dq.back_mut().unwrap() = 25;
    dq[2] = 15;
    assert_eq!(dq[0], 2);
    assert_eq!(dq[2], 15);
    assert_eq!(dq[3], 25);

    assert_eq!(dq.pop_front().unwrap(), 2);
    assert_eq!(dq.pop_back().unwrap(), 25);
    for i in 0usize..12 {
        dq.push_back(100 + i);
    }
    assert_eq!(dq.len(), 14);
    assert_eq!(dq[0], 5);
    assert_eq!(dq[1], 15);
    assert_eq!(dq[13], 111);

    DROPS.store(0, Ordering::Relaxed);
    {
        let mut tdq: VecDeque<Tracked> = VecDeque::with_capacity(2);
        tdq.push_back(Tracked(1));
        tdq.push_back(Tracked(2));
        drop(tdq.pop_front().unwrap());
        assert_eq!(DROPS.load(Ordering::Relaxed), 1);
        tdq.push_back(Tracked(3));
        tdq.push_back(Tracked(4));
        tdq.push_front(Tracked(0));
        assert_eq!(tdq.len(), 4);
        assert_eq!(tdq[0].0, 0);
        assert_eq!(tdq[3].0, 4);
        tdq.clear();
        assert_eq!(DROPS.load(Ordering::Relaxed), 5);
        assert!(tdq.is_empty());
        tdq.push_back(Tracked(9));
        tdq.push_back(Tracked(10));
    }
    assert_eq!(DROPS.load(Ordering::Relaxed), 7);
}

fn test_str_patterns_and_iterators() {
    let (a, b) = "mov\t rax, rbx".split_once(char::is_whitespace).unwrap();
    assert!(a == "mov");
    assert!(b == " rax, rbx");
    assert!("nospace".split_once(char::is_whitespace).is_none());

    let (l, r) = "foo_123:bar".split_once(|c: char| c == ':' || c == ';').unwrap();
    assert!(l == "foo_123");
    assert!(r == "bar");

    assert!("1b".strip_suffix(['b', 'B']).unwrap() == "1");
    assert!("2B".strip_suffix(['b', 'B']).unwrap() == "2");
    assert!("3x".strip_suffix(['b', 'B']).is_none());
    assert!(matches!("abc-def+ghi".find(['+', '-']), Some(3)));
    assert!("abcdef".find(['+', '-']).is_none());
    assert!("\"hello\"".trim_matches('"') == "hello");
    assert!("[a, b!]".trim_end_matches(['!', ']']) == "[a, b");
    assert!("@@foo".trim_start_matches(['@', '%']) == "foo");

    let prefixes = ["add", "sub", "mul"];
    assert!(prefixes.iter().any(|p| "sub_imm".starts_with(p)));
    assert!(!prefixes.iter().any(|p| "div_imm".starts_with(p)));
    let needle = String::from("bar");
    assert!("bar_baz".starts_with(&needle));
    assert!("foo_bar_baz".contains(&needle));
    assert!(!"foo_baz".contains(&needle));

    let parts: Vec<(usize, &str)> = "a::b::c".split("::").enumerate().collect();
    assert_eq!(parts.len(), 3);
    assert_eq!(parts[0].0, 0);
    assert!(parts[0].1 == "a");
    assert!(parts[2].1 == "c");
    assert!("x::y::z".split("::").nth(1).unwrap() == "y");

    let inc_arr: Vec<&str> = "a,b c]d".split_inclusive([' ', ',', ']']).collect();
    assert_eq!(inc_arr.len(), 4);
    assert!(inc_arr[0] == "a,");
    assert!(inc_arr[1] == "b ");
    assert!(inc_arr[2] == "c]");
    assert!(inc_arr[3] == "d");

    let inc_ch: Vec<&str> = "l1\nl2\n".split_inclusive('\n').collect();
    assert_eq!(inc_ch.len(), 2);
    assert!(inc_ch[0] == "l1\n");
    assert!(inc_ch[1] == "l2\n");
    assert!("".split_inclusive('\n').next().is_none());

    let rs: Vec<&str> = "a/b/c".rsplit('/').collect();
    assert_eq!(rs.len(), 3);
    assert!(rs[0] == "c");
    assert!(rs[1] == "b");
    assert!(rs[2] == "a");

    let rsn: Vec<&str> = "a/b/c/d".rsplitn(2, '/').collect();
    assert_eq!(rsn.len(), 2);
    assert!(rsn[0] == "d");
    assert!(rsn[1] == "a/b/c");

    let pat = String::from("ab");
    let mi: Vec<(usize, &str)> = "zzab12abab".match_indices(&pat).collect();
    assert_eq!(mi.len(), 3);
    assert_eq!(mi[0].0, 2);
    assert!(mi[0].1 == "ab");
    assert_eq!(mi[1].0, 6);
    assert_eq!(mi[2].0, 8);
}

fn test_string_collect_extend_cloned_and_misc() {
    let chars = ['h', 'i', '!'];
    let s1: String = chars.iter().collect();
    assert!(s1 == "hi!");

    let s2: String = "abcdef".chars().take(4).collect();
    assert!(s2 == "abcd");

    let s3: String = (0u8..3)
        .map(|i| {
            let mut tmp = String::new();
            tmp.push((b'x' + i) as char);
            tmp
        })
        .collect();
    assert!(s3 == "xyz");

    let mut esc = String::new();
    for b in [b'A', b'\t', b'\r', b'\n', b'\\', b'\'', b'"', 0x01u8, 0x7fu8] {
        esc.extend(std::ascii::escape_default(b).map(char::from));
    }
    assert!(esc == "A\\t\\r\\n\\\\\\'\\\"\\x01\\x7f");

    let src = vec![String::from("one"), String::from("two")];
    let cloned: Vec<String> = src.iter().cloned().collect();
    assert_eq!(cloned.len(), 2);
    assert!(cloned[0] == "one");
    assert!(cloned[1] == "two");

    let opt_some: Option<u32> = Some(10);
    let opt_none: Option<u32> = None;
    assert!(opt_some.is_some_and(|v| v > 5));
    assert!(!opt_some.is_some_and(|v| v > 20));
    assert!(!opt_none.is_some_and(|v| v == 0));

    let cow_b: Cow<'_, str> = Cow::Borrowed("borrowed");
    let cow_o: Cow<'_, str> = Cow::Owned(String::from("owned"));
    let mut formatted = String::new();
    write!(&mut formatted, "{cow_b}:{cow_o}").unwrap();
    assert!(formatted == "borrowed:owned");

    let nums = [1u32, 2, 3, 4, 5, 6];
    let f_it = nums.iter().filter(|&&x| x % 2 == 0);
    let f_clone = f_it.clone();
    let v1: Vec<u32> = f_it.copied().collect();
    let v2: Vec<u32> = f_clone.copied().collect();
    assert_eq!(v1.len(), 3);
    assert_eq!(v2.len(), 3);
    assert_eq!(v1[2], 6);
    assert_eq!(v2[0], 2);

    let sub = unsafe { nums.get_unchecked(1..4) };
    assert_eq!(sub.len(), 3);
    assert_eq!(sub[0], 2);
    assert_eq!(sub[2], 4);
}

#[cfg(target_arch = "x86_64")]
fn test_sse2_intrinsics() {
    use std::arch::x86_64::{_mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8, _mm_set1_epi8};
    let buf: [u8; 16] = *b"ab,cd,efghijkl,m";
    let mask = unsafe {
        let v = _mm_loadu_si128(buf.as_ptr() as *const _);
        let needle = _mm_set1_epi8(b',' as i8);
        let eq = _mm_cmpeq_epi8(v, needle);
        _mm_movemask_epi8(eq) as u32
    };
    assert_eq!(mask, (1u32 << 2) | (1u32 << 5) | (1u32 << 14));
}

#[cfg(not(target_arch = "x86_64"))]
fn test_sse2_intrinsics() {}

fn main() {
    test_vec_deque();
    test_str_patterns_and_iterators();
    test_string_collect_extend_cloned_and_misc();
    test_sse2_intrinsics();
    println!("c29-asm-syntax-stdlib-ok");
}
