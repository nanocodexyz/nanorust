// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/foreign/src"
// RUN: printf '[package]\nname="w7_iterator"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nforeign={path="foreign"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="foreign"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/foreign/Cargo.toml"
// RUN: sed '/^\/\/ CONSUMER/,$d' "%s" | grep -v '^//' > "%t.dir/foreign/src/lib.rs"
// RUN: sed '1,/^\/\/ CONSUMER/d' "%s" > "%t.dir/src/main.rs"
// RUN: env PATH=/usr/bin:/bin NANORUST_STORE="%t.dir/store" NANORUST_LD_STRICT=1 %nanorust build --manifest-path "%t.dir/Cargo.toml" --target-dir "%t.dir/out" -j 2
// RUN: "%t.dir/out/debug/w7_iterator" | %FileCheck "%s"
// CHECK: external static ok, remaining 3 then 1

unsafe extern "C" {
    #[link_name = "environ"]
    pub static ENVIRONMENT: *const *const u8;
}

// CONSUMER
unsafe extern "C" {
    static environ: *const *const u8;
}

struct Counter(usize);

impl Iterator for Counter {
    type Item = usize;

    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 {
            None
        } else {
            self.0 -= 1;
            Some(self.0)
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.0, Some(self.0))
    }

    fn nth(&mut self, n: usize) -> Option<usize> {
        if n >= self.len() {
            self.0 = 0;
            None
        } else {
            self.0 -= n;
            self.next()
        }
    }
}

impl ExactSizeIterator for Counter {}

struct Header {
    bytes: [u8; 4],
}

impl Header {
    const fn as_bytes(&self) -> &[u8] {
        unsafe { core::slice::from_raw_parts(self.bytes.as_ptr(), self.bytes.len()) }
    }

    const fn name(&self) -> &str {
        match core::str::from_utf8(self.as_bytes()) {
            Ok(name) => name,
            Err(_) => panic!("bad header"),
        }
    }
}

const LABEL: &str = Header { bytes: [100, 97, 116, 97] }.name();

struct Batch<T>(std::marker::PhantomData<T>);

trait Measure<F> {
    fn width(&self) -> usize;
}

impl Measure<u16> for u8 {
    fn width(&self) -> usize {
        2
    }
}

impl<T: Measure<F>, F> Measure<Batch<F>> for [T] {
    fn width(&self) -> usize {
        self.len() * self[0].width()
    }
}

impl<T: Measure<F>, F> Measure<Batch<F>> for &[T] {
    fn width(&self) -> usize {
        (**self).width()
    }
}

struct Payload<T>(T);
struct Decoded<T>(T);

impl<T> From<Payload<T>> for Decoded<T> {
    fn from(x: Payload<T>) -> Self {
        Decoded(x.0)
    }
}

impl<T> Decoded<T>
where
    Self: From<Payload<u8>>,
{
    fn parse() -> Option<Self> {
        Some(Payload(3u8).into())
    }
}

impl<T> Decoded<T> {
    fn valid(&self) -> bool {
        true
    }
}

fn main() {
    unsafe {
        assert!(!foreign::ENVIRONMENT.is_null());
        assert!(foreign::ENVIRONMENT == environ);
    }
    #[cfg(target_arch = "x86_64")]
    unsafe {
        use core::arch::x86_64::{_mm256_extract_epi32, _mm256_setr_epi32};
        let vector = _mm256_setr_epi32(19, 20, 21, 22, 23, 24, 25, -26);
        assert_eq!(_mm256_extract_epi32(vector, 1), 20);
        assert_eq!(_mm256_extract_epi32::<7>(vector), -26);
    }
    assert_eq!(LABEL, "data");
    let sample: &[u8] = &[7, 8, 9];
    assert_eq!(<&[u8] as Measure<Batch<u16>>>::width(&sample), 6);
    assert_eq!(Decoded::parse().map(|x| x.valid()), Some(true));
    let mut out = [0u8; 5];
    let mut chunks = out.chunks_exact_mut(2);
    let mut bytes = sample.iter();
    let mut pairs = chunks.by_ref().zip(bytes.by_ref());
    assert_eq!(pairs.len(), 2);
    assert!(pairs.next().is_some());
    assert_eq!(pairs.len(), 1);
    let mut counter = Counter(3);
    let first = (&mut counter).len();
    assert_eq!(counter.nth(1), Some(1));
    let second = (&mut counter).len();
    assert!(counter.nth(1).is_none());
    assert_eq!(counter.len(), 0);
    println!("external static ok, remaining {} then {}", first, second);
}
