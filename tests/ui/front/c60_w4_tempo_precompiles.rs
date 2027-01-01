// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="w4_vectors"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: printf 'pub fn check(n: u32) { checked!(n == 42); }\n' > "%t.dir/src/child.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/usr/bin:/bin NANORUST_LD_STRICT=1 %nanorust build -j 2
// RUN: "%t.dir/target/debug/w4_vectors" | %FileCheck "%s"
// RUN: sh -c 'if grep -qw avx512vl /proc/cpuinfo; then "$1" wide | "$2" "$3" --check-prefix=WIDE; fi' _ "%t.dir/target/debug/w4_vectors" %FileCheck "%s"
// CHECK: reader and crc ok
// WIDE: permutation ok

cfg_if! {
    if #[cfg(any())] {
        macro_rules! checked { ($cond:expr) => { assert!(!$cond) }; }
    } else {
        macro_rules! checked { ($cond:expr) => { assert!($cond) }; }
    }
}
mod child;

trait Sink {
    fn write(&mut self, bytes: &[u8]);
    fn byte(&mut self, value: u8) { self.write(&[value]); }
}
impl<T: Sink + ?Sized> Sink for &mut T {
    fn write(&mut self, bytes: &[u8]) { (**self).write(bytes); }
    fn byte(&mut self, value: u8) { (**self).byte(value); }
}
impl Sink for &mut [u8] {
    fn write(&mut self, bytes: &[u8]) { self[0] = bytes[0]; }
}
fn send(mut dst: impl Sink) {
    dst.byte(core::convert::identity(42));
}

struct Stream<T>(T);
struct Output<T> {
    value: T,
}

trait Finish {
    type Reader;
    fn finish(self) -> Self::Reader;
}
trait Reset: Finish {
    fn reset(&mut self) -> Self::Reader;
}
impl<T> Finish for Stream<T> {
    type Reader = Output<T>;
    fn finish(self) -> Self::Reader {
        let value = self.0;
        Self::Reader { value }
    }
}
impl<T: Copy> Reset for Stream<T> {
    fn reset(&mut self) -> Self::Reader {
        Self::Reader { value: self.0 }
    }
}

fn boxed(n: u32) -> u32 {
    extern crate alloc as heap;
    use heap::boxed::Box as HeapBox;
    *HeapBox::new(n)
}

#[cfg(target_arch = "x86_64")]
fn crc_and_blend() {
    use core::arch::x86_64::*;
    unsafe {
        let crc = _mm_crc32_u64(u64::MAX, 0x3837363534333231);
        assert!(crc <= 0xffff_ffff);
        assert_eq!(!_mm_crc32_u8(crc as u32, b'9'), 0xe3069283);
        let low = _mm_crc32_u32(u32::MAX, 0x34333231);
        let mid = _mm_crc32_u16(low, 0x3635);
        assert_eq!(_mm_crc32_u16(mid, 0x3837), crc as u32);

        let first = _mm_set1_epi32(0x11223344);
        let second = _mm_insert_epi32::<2>(first, 0x55667700);
        let mask = _mm_set1_epi32(0x00807f80);
        let mixed = _mm_blendv_epi8(first, second, mask);
        let mut out = [0i32; 4];
        _mm_storeu_si128(out.as_mut_ptr().cast(), mixed);
        assert!(out[0] == 0x11223344 && out[2] == 0x11663300 && out[3] == 0x11223344);
    }
}

#[cfg(target_arch = "x86_64")]
fn wide() {
    use core::arch::x86_64::*;
    static REVERSE: core::arch::x86_64::__m512i = unsafe { core::mem::transmute([7u64, 6, 5, 4, 3, 2, 1, 0]) };
    unsafe {
        let sum = _mm256_adds_epu8(_mm256_set1_epi8(-6), _mm256_set1_epi8(25));
        let clipped = _mm256_min_epu8(sum, _mm256_set1_epi8(35));
        let shifted = _mm256_slli_epi16::<4>(clipped);
        let mut words = [0u16; 16];
        _mm256_storeu_si256(words.as_mut_ptr().cast(), shifted);
        assert!(words[0] == 0x3230 && words[15] == 0x3230);
        let input = _mm_set_epi64x(25, 12);
        let extended = _mm512_castsi128_si512(input);
        let lo = _mm512_castsi512_si128(extended);
        let vector = _mm512_set_epi64(18, 17, 16, 15, 14, 13, 12, 11);
        let reversed = _mm512_permutexvar_epi64(REVERSE, vector);
        let pair = _mm512_castsi512_si128(reversed);
        let result = _mm_ternarylogic_epi64::<0x96>(lo, pair, _mm_set_epi64x(3, 1));
        assert_eq!(_mm_extract_epi64::<0>(result), 31);
        assert_eq!(_mm_extract_epi64::<1>(result), 11);
    }
    println!("permutation ok");
}

fn main() {
    let mut first = [0u8; 1];
    send(&mut first[..]);
    child::check(first[0] as u32);
    let mut stream = Stream(boxed(42));
    assert_eq!(stream.reset().value, 42);
    assert_eq!(stream.finish().value, 42);
    #[cfg(target_arch = "x86_64")]
    {
        crc_and_blend();
        if std::env::args().nth(1).is_some() {
            wide();
        }
    }
    println!("reader and crc ok");
}
