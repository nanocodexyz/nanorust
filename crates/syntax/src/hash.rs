pub const SEED_A: u64 = 0x243f_6a88_85a3_08d3;
pub const SEED_B: u64 = 0x1319_8a2e_0370_7344;
const MULTIPLIER_A: u64 = 0xa076_1d64_78bd_642f;
const MULTIPLIER_B: u64 = 0xe703_7ed1_a0b4_28db;

#[inline]
fn fold(a: u64, b: u64) -> u64 {
    let product = (a as u128).wrapping_mul(b as u128);
    (product as u64) ^ ((product >> 64) as u64)
}

#[derive(Clone, Copy)]
pub struct Hasher {
    a: u64,
    b: u64,
    length: u64,
}

impl Default for Hasher {
    fn default() -> Hasher {
        Hasher::new()
    }
}

impl Hasher {
    pub fn new() -> Hasher {
        Hasher {
            a: SEED_A,
            b: SEED_B,
            length: 0,
        }
    }

    #[inline]
    pub fn word(&mut self, word: u64) {
        self.a = fold(self.a ^ word, MULTIPLIER_A);
        self.b = fold(self.b ^ word.rotate_left(29), MULTIPLIER_B) ^ self.a.rotate_left(17);
        self.length += 8;
    }

    #[inline]
    pub fn bytes(&mut self, bytes: &[u8]) {
        let (chunks, rest) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.word(u64::from_le_bytes(*chunk));
        }
        let mut tail = [0u8; 8];
        tail[..rest.len()].copy_from_slice(rest);
        self.word(u64::from_le_bytes(tail) ^ ((rest.len() as u64) << 56));
    }

    pub fn finish(&self) -> u128 {
        let a = fold(self.a ^ self.length, MULTIPLIER_B) ^ self.b;
        let b = fold(self.b ^ a, MULTIPLIER_A) ^ self.a.rotate_left(31);
        ((a as u128) << 64) | b as u128
    }
}

pub fn hash_bytes(bytes: &[u8]) -> u128 {
    let mut hasher = Hasher::new();
    hasher.bytes(bytes);
    hasher.finish()
}
