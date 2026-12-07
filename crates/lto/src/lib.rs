mod codec;
mod dedup;
mod fast;
mod image;
mod pack;
mod reference;
mod thin;

pub use fast::{FastStats, Generated, LtoError, LtoInput, Prepared, generate, link_and_generate, prepare, write};
pub use image::{CHUNK_ITEMS, IMAGE_MAGIC, IMAGE_VERSION, Image, ShellFunc, decode_image, encode_image, summarize};
pub use pack::{PACK_MAGIC, PACK_VERSION, Pack, build_pack};
pub use reference::{ReferenceInput, reference_link_and_generate};

use std::hash::{BuildHasher, Hasher};

#[derive(Default, Clone, Copy)]
pub struct FxBuild;

#[derive(Default)]
pub struct FxHasher {
    state: u64,
}

impl BuildHasher for FxBuild {
    type Hasher = FxHasher;

    #[inline(always)]
    fn build_hasher(&self) -> FxHasher {
        FxHasher::default()
    }
}

impl Hasher for FxHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.state
    }

    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        const SEED: u64 = 0x517cc1b727220a95;
        let mut state = self.state;
        let (chunks, rest) = bytes.as_chunks::<8>();
        for chunk in chunks {
            let word = u64::from_ne_bytes(*chunk);
            state = (state.rotate_left(5) ^ word).wrapping_mul(SEED);
        }
        if !rest.is_empty() {
            let mut word = 0u64;
            for (index, &byte) in rest.iter().enumerate() {
                word |= u64::from(byte) << (index * 8);
            }
            state = (state.rotate_left(5) ^ word).wrapping_mul(SEED);
        }
        self.state = state;
    }

    #[inline(always)]
    fn write_u64(&mut self, value: u64) {
        self.state = (self.state.rotate_left(5) ^ value).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline(always)]
    fn write_u32(&mut self, value: u32) {
        self.write_u64(u64::from(value));
    }

    #[inline(always)]
    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }
}
