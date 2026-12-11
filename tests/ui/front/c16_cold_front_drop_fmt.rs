// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "seed_sysroot"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t.dir/seed/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/seed/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/seed" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: printf '[package]\nname = "c16_cold_front_drop_fmt"\nversion = "0.1.0"\nedition = "2024"\n' > "%t.dir/crate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/main.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/c16_cold_front_drop_fmt"

use core::cell::{Cell, RefCell, UnsafeCell};
use core::fmt;
use core::ops::RangeInclusive;

struct Tag(u8);

impl fmt::Debug for Tag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self.0 {
            1 => "A",
            2 => "B",
            3 => "C",
            _ => "X",
        };
        f.write_str(s)
    }
}

#[derive(Debug)]
struct SimRng {
    state: [Tag; 2],
    items: Vec<Tag>,
    opt_some: Option<Tag>,
    opt_none: Option<Tag>,
}

struct SliceWrap<'a>(&'a [Tag]);

impl fmt::Debug for SliceWrap<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.0, f)
    }
}

struct DropCounter<'a> {
    drops: &'a Cell<u32>,
    payload: Vec<u32>,
}

impl Drop for DropCounter<'_> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1 + self.payload.len() as u32);
    }
}

#[allow(dead_code)]
enum BigEnum<'a> {
    V0,
    V1,
    V2,
    V3,
    V4,
    V5,
    V6,
    V7,
    V8,
    V9,
    V10,
    V11,
    V12,
    V13(Vec<u32>),
    V15(DropCounter<'a>),
    V16(Box<DropCounter<'a>>),
}

struct Buf {
    data: Vec<u8>,
}

impl fmt::Write for Buf {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for b in s.as_bytes() {
            self.data.push(*b);
        }
        Ok(())
    }

    fn write_char(&mut self, c: char) -> fmt::Result {
        self.data.push(c as u8);
        Ok(())
    }

    fn write_fmt(&mut self, args: fmt::Arguments<'_>) -> fmt::Result {
        fmt::write(self, args)
    }
}

fn eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn main() {
    let mut items = Vec::new();
    items.push(Tag(2));
    items.push(Tag(3));
    let rng = SimRng {
        state: [Tag(1), Tag(2)],
        items,
        opt_some: Some(Tag(3)),
        opt_none: None,
    };
    let mut buf = Buf { data: Vec::new() };
    let _ = fmt::write(&mut buf, format_args!("{:?}", rng));
    assert!(eq_bytes(
        &buf.data,
        b"SimRng { state: [A, B], items: [B, C], opt_some: Some(C), opt_none: None }",
    ));

    let sl_arr = [Tag(1), Tag(3)];
    let mut sbuf = Buf { data: Vec::new() };
    let _ = fmt::write(&mut sbuf, format_args!("{:?}", SliceWrap(&sl_arr)));
    assert!(eq_bytes(&sbuf.data, b"[A, C]"));

    let drops = Cell::new(0u32);
    {
        let mut p1 = Vec::new();
        p1.push(11u32);
        p1.push(22u32);
        let mut p2 = Vec::new();
        p2.push(33u32);
        let mut v13 = Vec::new();
        v13.push(1u32);
        v13.push(2u32);
        let e1 = BigEnum::V13(v13);
        let e3 = BigEnum::V15(DropCounter {
            drops: &drops,
            payload: p1,
        });
        let e4 = BigEnum::V16(Box::new(DropCounter {
            drops: &drops,
            payload: p2,
        }));
        let _ = (&e1, &e3, &e4);
    }
    assert!(drops.get() == 5);

    let collected: Vec<u32> = [1u32, 2, 3, 4].iter().map(|x| *x * 10).collect();
    assert!(collected.len() == 4 && collected[0] == 10 && collected[3] == 40);

    let ok_res: Result<Vec<u32>, u32> = [2u32, 4].iter().map(|x| Ok(*x + 1)).collect();
    let v1 = ok_res.unwrap();
    assert!(v1.len() == 2 && v1[0] == 3 && v1[1] == 5);

    let ok_opt: Option<Vec<u32>> = [3u32, 6].iter().map(|x| Some(*x + 2)).collect();
    let v2 = ok_opt.unwrap();
    assert!(v2.len() == 2 && v2[0] == 5 && v2[1] == 8);

    let chars = ['a', 'b', 'c'];
    let s: String = chars.iter().copied().collect();
    assert!(eq_bytes(s.as_bytes(), b"abc"));

    let mut r = 3u32..6u32;
    assert!(r.contains(&3));
    assert!(!r.contains(&6));
    assert!(matches!(r.next(), Some(3)));
    assert!(matches!(r.next(), Some(4)));
    assert!(matches!(r.next(), Some(5)));
    assert!(r.next().is_none());

    let ri = RangeInclusive::new(10i32, 12i32);
    assert!(ri.contains(&10));
    assert!(ri.contains(&12));
    assert!(!ri.contains(&13));

    assert!(matches!(true.then(|| 42u32), Some(42)));
    assert!(false.then(|| 42u32).is_none());

    let mut hello = String::new();
    hello.push_str("hello");
    let os = Some(hello);
    assert!(eq_bytes(os.as_deref().unwrap().as_bytes(), b"hello"));
    let on: Option<String> = None;
    assert!(on.as_deref().is_none());

    let y_i64: i64 = -42;
    assert!((-128..=127).contains(&y_i64));
    assert!(!(-128..=127).contains(&200i64));

    let uc = UnsafeCell::new(123u32);
    assert!(unsafe { *uc.get() } == 123);

    let _rc = RefCell::new(99u32);
}

