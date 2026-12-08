use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
pub struct FastHasher(u64);

impl FastHasher {
    #[inline(always)]
    fn add(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl Hasher for FastHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let (chunks, rest) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.add(u64::from_le_bytes(*chunk));
        }
        if !rest.is_empty() {
            let word = match rest.len() {
                1 => u64::from(rest[0]),
                2 => u64::from(u16::from_le_bytes([rest[0], rest[1]])),
                3 => u64::from(u16::from_le_bytes([rest[0], rest[1]])) | (u64::from(rest[2]) << 16),
                4 => u64::from(u32::from_le_bytes([rest[0], rest[1], rest[2], rest[3]])),
                5 => u64::from(u32::from_le_bytes([rest[0], rest[1], rest[2], rest[3]])) | (u64::from(rest[4]) << 32),
                6 => {
                    u64::from(u32::from_le_bytes([rest[0], rest[1], rest[2], rest[3]]))
                        | (u64::from(u16::from_le_bytes([rest[4], rest[5]])) << 32)
                }
                _ => {
                    u64::from(u32::from_le_bytes([rest[0], rest[1], rest[2], rest[3]]))
                        | (u64::from(u16::from_le_bytes([rest[4], rest[5]])) << 32)
                        | (u64::from(rest[6]) << 48)
                }
            };
            self.add(word);
        }
    }

    #[inline(always)]
    fn write_i8(&mut self, value: i8) {
        self.add(u64::from(value as u8));
    }

    #[inline(always)]
    fn write_i16(&mut self, value: i16) {
        self.add(u64::from(value as u16));
    }

    #[inline(always)]
    fn write_i128(&mut self, value: i128) {
        self.add(value as u64);
        self.add(((value as u128) >> 64) as u64);
    }

    #[inline(always)]
    fn write_u8(&mut self, value: u8) {
        self.add(u64::from(value));
    }

    #[inline(always)]
    fn write_u16(&mut self, value: u16) {
        self.add(u64::from(value));
    }

    #[inline(always)]
    fn write_u32(&mut self, value: u32) {
        self.add(u64::from(value));
    }

    #[inline(always)]
    fn write_u64(&mut self, value: u64) {
        self.add(value);
    }

    #[inline(always)]
    fn write_u128(&mut self, value: u128) {
        self.add(value as u64);
        self.add((value >> 64) as u64);
    }

    #[inline(always)]
    fn write_usize(&mut self, value: usize) {
        self.add(value as u64);
    }

    #[inline(always)]
    fn write_i32(&mut self, value: i32) {
        self.add(u64::from(value as u32));
    }

    #[inline(always)]
    fn write_i64(&mut self, value: i64) {
        self.add(value as u64);
    }

    #[inline(always)]
    fn write_isize(&mut self, value: isize) {
        self.add(value as u64);
    }

    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0
    }
}

pub type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;
pub type FastSet<K> = HashSet<K, BuildHasherDefault<FastHasher>>;
