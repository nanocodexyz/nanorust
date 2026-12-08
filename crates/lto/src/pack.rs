use nanorust_fncache::Key;

pub const PACK_MAGIC: &[u8; 8] = b"NRLTOPAK";
pub const PACK_VERSION: u32 = 1;
const HEADER_BYTES: usize = 8 + 4 + 4;

pub struct Pack<'a> {
    bytes: &'a [u8],
    count: usize,
    keys_at: usize,
    offsets_at: usize,
    data_at: usize,
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("four bytes"))
}

fn u64_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().expect("eight bytes"))
}

impl<'a> Pack<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Pack<'a>, String> {
        if bytes.len() < HEADER_BYTES || &bytes[..8] != PACK_MAGIC {
            return Err("not an LTO record pack".to_string());
        }
        let version = u32_at(bytes, 8);
        if version != PACK_VERSION {
            return Err(format!("LTO record pack version {version}"));
        }
        let count = u32_at(bytes, 12) as usize;
        let keys_at = HEADER_BYTES;
        let offsets_at = keys_at + count * 16;
        let data_at = offsets_at + (count + 1) * 8;
        if data_at > bytes.len() {
            return Err("truncated LTO record pack".to_string());
        }
        let pack = Pack {
            bytes,
            count,
            keys_at,
            offsets_at,
            data_at,
        };
        let mut previous = 0u64;
        for index in 0..=count {
            let offset = u64_at(bytes, offsets_at + index * 8);
            if offset < previous || data_at as u64 + offset > bytes.len() as u64 {
                return Err("LTO record pack offsets out of order".to_string());
            }
            previous = offset;
        }
        if data_at as u64 + previous != bytes.len() as u64 {
            return Err("trailing bytes after LTO record pack".to_string());
        }
        for index in 1..count {
            if pack.key(index - 1) >= pack.key(index) {
                return Err("LTO record pack keys are not strictly sorted".to_string());
            }
        }
        Ok(pack)
    }

    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    #[inline(always)]
    fn key(&self, index: usize) -> Key {
        let at = self.keys_at + index * 16;
        Key::from_bytes(self.bytes[at..at + 16].try_into().expect("sixteen bytes"))
    }

    #[inline(always)]
    fn slice_at(&self, index: usize) -> &'a [u8] {
        let start = u64_at(self.bytes, self.offsets_at + index * 8) as usize;
        let end = u64_at(self.bytes, self.offsets_at + (index + 1) * 8) as usize;
        &self.bytes[self.data_at + start..self.data_at + end]
    }

    pub fn get(&self, key: Key) -> Option<&'a [u8]> {
        if self.count == 0 {
            return None;
        }
        let (mut low, mut high) = (0usize, self.count);
        for _ in 0..2 {
            if high - low <= 16 {
                break;
            }
            let k_lo = self.key(low);
            match k_lo.cmp(&key) {
                std::cmp::Ordering::Equal => return Some(self.slice_at(low)),
                std::cmp::Ordering::Greater => return None,
                std::cmp::Ordering::Less => {}
            }
            let last = high - 1;
            let k_hi = self.key(last);
            match k_hi.cmp(&key) {
                std::cmp::Ordering::Equal => return Some(self.slice_at(last)),
                std::cmp::Ordering::Less => return None,
                std::cmp::Ordering::Greater => {}
            }
            let span = k_hi.0[0].saturating_sub(k_lo.0[0]);
            if span == 0 {
                break;
            }
            let delta = key.0[0].saturating_sub(k_lo.0[0]);
            let step = ((u128::from(delta) * u128::from((last - low) as u64)) / u128::from(span)) as usize;
            let middle = low + step.clamp(1, last - low - 1);
            match self.key(middle).cmp(&key) {
                std::cmp::Ordering::Equal => return Some(self.slice_at(middle)),
                std::cmp::Ordering::Less => low = middle + 1,
                std::cmp::Ordering::Greater => high = middle,
            }
        }
        while low < high {
            let middle = low + ((high - low) >> 1);
            match self.key(middle).cmp(&key) {
                std::cmp::Ordering::Less => low = middle + 1,
                std::cmp::Ordering::Greater => high = middle,
                std::cmp::Ordering::Equal => return Some(self.slice_at(middle)),
            }
        }
        None
    }
}

pub fn build_pack(entries: &mut Vec<(Key, Vec<u8>)>) -> Vec<u8> {
    entries.sort_unstable_by_key(|entry| entry.0);
    entries.dedup_by(|a, b| a.0 == b.0);
    let total: usize = entries.iter().map(|(_, bytes)| bytes.len()).sum();
    let mut out = Vec::with_capacity(HEADER_BYTES + entries.len() * 24 + 8 + total);
    out.extend_from_slice(PACK_MAGIC);
    out.extend_from_slice(&PACK_VERSION.to_le_bytes());
    out.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for (key, _) in entries.iter() {
        out.extend_from_slice(&key.to_bytes());
    }
    let mut offset = 0u64;
    out.extend_from_slice(&offset.to_le_bytes());
    for (_, bytes) in entries.iter() {
        offset += bytes.len() as u64;
        out.extend_from_slice(&offset.to_le_bytes());
    }
    for (_, bytes) in entries.iter() {
        out.extend_from_slice(bytes);
    }
    out
}
