const ROUND_CONSTANTS: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be,
    0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa,
    0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85,
    0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f,
    0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const INITIAL_STATE: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

pub const BLOCK_BYTES: usize = 64;
pub const DIGEST_BYTES: usize = 32;
pub const DIGEST_HEX_BYTES: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Digest(pub [u8; DIGEST_BYTES]);

impl Digest {
    pub fn hex(&self) -> String {
        const DIGITS: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(DIGEST_HEX_BYTES);
        for byte in self.0 {
            out.push(DIGITS[usize::from(byte >> 4)] as char);
            out.push(DIGITS[usize::from(byte & 15)] as char);
        }
        assert_eq!(out.len(), DIGEST_HEX_BYTES);
        out
    }

    pub fn from_hex(text: &str) -> Option<Digest> {
        if text.len() != DIGEST_HEX_BYTES {
            return None;
        }
        let mut out = [0u8; DIGEST_BYTES];
        for (index, pair) in text.as_bytes().as_chunks::<2>().0.iter().enumerate() {
            let high = hex_value(pair[0])?;
            let low = hex_value(pair[1])?;
            out[index] = (high << 4) | low;
        }
        Some(Digest(out))
    }
}

impl std::fmt::Debug for Digest {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.hex())
    }
}

impl std::fmt::Display for Digest {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.hex())
    }
}

fn hex_value(digit: u8) -> Option<u8> {
    match digit {
        b'0'..=b'9' => Some(digit - b'0'),
        b'a'..=b'f' => Some(digit - b'a' + 10),
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Engine {
    Portable,
    Accelerated,
}

#[derive(Clone)]
pub struct Sha256 {
    state: [u32; 8],
    buffer: [u8; BLOCK_BYTES],
    buffered: usize,
    total_bytes: u64,
    engine: Engine,
}

impl Default for Sha256 {
    fn default() -> Sha256 {
        Sha256::new()
    }
}

impl Sha256 {
    pub fn new() -> Sha256 {
        Sha256::with_engine(best_engine())
    }

    pub fn with_engine(engine: Engine) -> Sha256 {
        assert!(engine == Engine::Portable || accelerated_available());
        Sha256 {
            state: INITIAL_STATE,
            buffer: [0; BLOCK_BYTES],
            buffered: 0,
            total_bytes: 0,
            engine,
        }
    }

    pub fn update(&mut self, mut bytes: &[u8]) {
        self.total_bytes += bytes.len() as u64;
        if self.buffered > 0 {
            let take = (BLOCK_BYTES - self.buffered).min(bytes.len());
            self.buffer[self.buffered..self.buffered + take].copy_from_slice(&bytes[..take]);
            self.buffered += take;
            bytes = &bytes[take..];
            if self.buffered < BLOCK_BYTES {
                return;
            }
            let block = self.buffer;
            compress(self.engine, &mut self.state, &block);
            self.buffered = 0;
        }
        let whole = bytes.len() - bytes.len() % BLOCK_BYTES;
        if whole > 0 {
            compress(self.engine, &mut self.state, &bytes[..whole]);
        }
        let rest = &bytes[whole..];
        self.buffer[..rest.len()].copy_from_slice(rest);
        self.buffered = rest.len();
        assert!(self.buffered < BLOCK_BYTES);
    }

    pub fn field(&mut self, tag: &str, bytes: &[u8]) {
        self.update(&(tag.len() as u64).to_le_bytes());
        self.update(tag.as_bytes());
        self.update(&(bytes.len() as u64).to_le_bytes());
        self.update(bytes);
    }

    pub fn finish(mut self) -> Digest {
        let bits = self.total_bytes.wrapping_mul(8);
        let mut tail = [0u8; BLOCK_BYTES * 2];
        tail[..self.buffered].copy_from_slice(&self.buffer[..self.buffered]);
        tail[self.buffered] = 0x80;
        let length = if self.buffered + 1 + 8 <= BLOCK_BYTES {
            BLOCK_BYTES
        } else {
            BLOCK_BYTES * 2
        };
        tail[length - 8..length].copy_from_slice(&bits.to_be_bytes());
        compress(self.engine, &mut self.state, &tail[..length]);
        let mut out = [0u8; DIGEST_BYTES];
        for (index, word) in self.state.iter().enumerate() {
            out[index * 4..index * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
        Digest(out)
    }
}

pub fn digest(bytes: &[u8]) -> Digest {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hasher.finish()
}

pub fn best_engine() -> Engine {
    if accelerated_available() {
        Engine::Accelerated
    } else {
        Engine::Portable
    }
}

#[cfg(target_arch = "x86_64")]
pub fn accelerated_available() -> bool {
    std::arch::is_x86_feature_detected!("sha")
        && std::arch::is_x86_feature_detected!("sse4.1")
        && std::arch::is_x86_feature_detected!("ssse3")
}

#[cfg(target_arch = "aarch64")]
pub fn accelerated_available() -> bool {
    std::arch::is_aarch64_feature_detected!("sha2")
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn accelerated_available() -> bool {
    false
}

fn compress(engine: Engine, state: &mut [u32; 8], blocks: &[u8]) {
    assert_eq!(blocks.len() % BLOCK_BYTES, 0);
    match engine {
        Engine::Portable => compress_portable(state, blocks),
        Engine::Accelerated => compress_accelerated(state, blocks),
    }
}

fn compress_portable(state: &mut [u32; 8], blocks: &[u8]) {
    for block in blocks.as_chunks::<BLOCK_BYTES>().0 {
        let mut schedule = [0u32; 64];
        for (index, word) in block.as_chunks::<4>().0.iter().enumerate() {
            schedule[index] = u32::from_be_bytes([word[0], word[1], word[2], word[3]]);
        }
        for index in 16..64 {
            let early = schedule[index - 15];
            let late = schedule[index - 2];
            let sigma0 = early.rotate_right(7) ^ early.rotate_right(18) ^ (early >> 3);
            let sigma1 = late.rotate_right(17) ^ late.rotate_right(19) ^ (late >> 10);
            schedule[index] = schedule[index - 16]
                .wrapping_add(sigma0)
                .wrapping_add(schedule[index - 7])
                .wrapping_add(sigma1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for index in 0..64 {
            let sum1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let choose = (e & f) ^ (!e & g);
            let first = h
                .wrapping_add(sum1)
                .wrapping_add(choose)
                .wrapping_add(ROUND_CONSTANTS[index])
                .wrapping_add(schedule[index]);
            let sum0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let majority = (a & b) ^ (a & c) ^ (b & c);
            let second = sum0.wrapping_add(majority);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(first);
            d = c;
            c = b;
            b = a;
            a = first.wrapping_add(second);
        }
        for (word, add) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *word = word.wrapping_add(add);
        }
    }
}

#[cfg(target_arch = "x86_64")]
fn compress_accelerated(state: &mut [u32; 8], blocks: &[u8]) {
    assert!(accelerated_available());
    unsafe { compress_sha_ni(state, blocks) }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
unsafe fn compress_sha_ni(state: &mut [u32; 8], blocks: &[u8]) {
    use std::arch::x86_64::*;
    let mask = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b, 0x0405_0607_0001_0203);
    let abef_input = unsafe { _mm_loadu_si128(state.as_ptr().cast()) };
    let efgh_input = unsafe { _mm_loadu_si128(state.as_ptr().add(4).cast()) };
    let tmp = _mm_shuffle_epi32(abef_input, 0xB1);
    let mut state1 = _mm_shuffle_epi32(efgh_input, 0x1B);
    let mut state0 = _mm_alignr_epi8(tmp, state1, 8);
    state1 = _mm_blend_epi16(state1, tmp, 0xF0);
    for block in blocks.as_chunks::<BLOCK_BYTES>().0 {
        let save0 = state0;
        let save1 = state1;
        let mut words = [_mm_setzero_si128(); 4];
        for (index, word) in words.iter_mut().enumerate() {
            let loaded = unsafe { _mm_loadu_si128(block.as_ptr().add(index * 16).cast()) };
            *word = _mm_shuffle_epi8(loaded, mask);
        }
        for round in 0..16 {
            let constants = unsafe { _mm_loadu_si128(ROUND_CONSTANTS.as_ptr().add(round * 4).cast()) };
            let current = words[round % 4];
            let message = _mm_add_epi32(current, constants);
            state1 = _mm_sha256rnds2_epu32(state1, state0, message);
            let high = _mm_shuffle_epi32(message, 0x0E);
            state0 = _mm_sha256rnds2_epu32(state0, state1, high);
            if round < 12 {
                let next = words[(round + 1) % 4];
                let third = words[(round + 3) % 4];
                let mixed = _mm_sha256msg1_epu32(current, next);
                let shifted = _mm_alignr_epi8(third, words[(round + 2) % 4], 4);
                let summed = _mm_add_epi32(mixed, shifted);
                words[round % 4] = _mm_sha256msg2_epu32(summed, third);
            }
        }
        state0 = _mm_add_epi32(state0, save0);
        state1 = _mm_add_epi32(state1, save1);
    }
    let tmp = _mm_shuffle_epi32(state0, 0x1B);
    state1 = _mm_shuffle_epi32(state1, 0xB1);
    let abef = _mm_blend_epi16(tmp, state1, 0xF0);
    let efgh = _mm_alignr_epi8(state1, tmp, 8);
    unsafe {
        _mm_storeu_si128(state.as_mut_ptr().cast(), abef);
        _mm_storeu_si128(state.as_mut_ptr().add(4).cast(), efgh);
    }
}

#[cfg(target_arch = "aarch64")]
fn compress_accelerated(state: &mut [u32; 8], blocks: &[u8]) {
    assert!(accelerated_available());
    unsafe { compress_arm(state, blocks) }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
unsafe fn compress_arm(state: &mut [u32; 8], blocks: &[u8]) {
    use std::arch::aarch64::*;
    let mut abcd = unsafe { vld1q_u32(state.as_ptr()) };
    let mut efgh = unsafe { vld1q_u32(state.as_ptr().add(4)) };
    for block in blocks.as_chunks::<BLOCK_BYTES>().0 {
        let save_abcd = abcd;
        let save_efgh = efgh;
        let mut words = [vdupq_n_u32(0); 4];
        for (index, word) in words.iter_mut().enumerate() {
            let bytes = unsafe { vld1q_u8(block.as_ptr().add(index * 16)) };
            *word = vreinterpretq_u32_u8(vrev32q_u8(bytes));
        }
        for round in 0..16 {
            let constants = unsafe { vld1q_u32(ROUND_CONSTANTS.as_ptr().add(round * 4)) };
            let current = words[round % 4];
            let message = vaddq_u32(current, constants);
            let previous = abcd;
            abcd = vsha256hq_u32(abcd, efgh, message);
            efgh = vsha256h2q_u32(efgh, previous, message);
            if round < 12 {
                let scheduled = vsha256su0q_u32(current, words[(round + 1) % 4]);
                words[round % 4] = vsha256su1q_u32(scheduled, words[(round + 2) % 4], words[(round + 3) % 4]);
            }
        }
        abcd = vaddq_u32(abcd, save_abcd);
        efgh = vaddq_u32(efgh, save_efgh);
    }
    unsafe {
        vst1q_u32(state.as_mut_ptr(), abcd);
        vst1q_u32(state.as_mut_ptr().add(4), efgh);
    }
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
fn compress_accelerated(state: &mut [u32; 8], blocks: &[u8]) {
    compress_portable(state, blocks)
}

pub const KNOWN_ANSWERS: [(&str, &str); 3] = [
    ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
    (
        "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
    ),
];

pub fn self_test() -> Result<(), String> {
    let mut engines = vec![Engine::Portable];
    if accelerated_available() {
        engines.push(Engine::Accelerated);
    }
    for engine in &engines {
        for (input, expected) in KNOWN_ANSWERS {
            let mut hasher = Sha256::with_engine(*engine);
            hasher.update(input.as_bytes());
            let got = hasher.finish().hex();
            if got != expected {
                return Err(format!("{engine:?} sha256({input:?}) = {got}, expected {expected}"));
            }
        }
        let mut hasher = Sha256::with_engine(*engine);
        for _ in 0..1_000_000 / 1000 {
            hasher.update(&[b'a'; 1000]);
        }
        let got = hasher.finish().hex();
        if got != "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0" {
            return Err(format!("{engine:?} sha256 of a million 'a' = {got}"));
        }
    }
    Ok(())
}
