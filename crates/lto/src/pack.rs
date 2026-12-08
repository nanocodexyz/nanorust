use nanorust_fncache::Key;

pub const PACK_MAGIC: [u8; 8] = *b"NRLTOPK1";
pub const PACK_VERSION: u32 = 2;

const HEADER_BYTES: usize = 32;
const SLOT_BYTES: usize = 28;

pub struct Pack<'a> {
    slots: &'a [u8],
    data: &'a [u8],
    count: usize,
    mask: usize,
}

impl<'a> Pack<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Self, String> {
        if bytes.len() < HEADER_BYTES {
            return Err("LTO pack header truncated".to_string());
        }
        if bytes[..8] != PACK_MAGIC {
            return Err("LTO pack bad magic".to_string());
        }
        let version = read_u32(bytes, 8);
        if version != PACK_VERSION {
            return Err(format!("LTO pack version {version}, expected {PACK_VERSION}"));
        }
        let count = read_u32(bytes, 12) as usize;
        let table_len = read_u32(bytes, 16) as usize;
        let data_off = usize::try_from(read_u64(bytes, 24)).map_err(|_| "LTO pack data offset overflow".to_string())?;
        if count == 0 {
            if table_len != 0 || data_off < HEADER_BYTES || data_off > bytes.len() {
                return Err("LTO pack empty layout invalid".to_string());
            }
            return Ok(Self {
                slots: &[],
                data: &bytes[data_off..],
                count: 0,
                mask: 0,
            });
        }
        if !table_len.is_power_of_two() || table_len <= count {
            return Err("LTO pack hash table length invalid".to_string());
        }
        let table_bytes = table_len
            .checked_mul(SLOT_BYTES)
            .ok_or_else(|| "LTO pack hash table overflow".to_string())?;
        let table_end = HEADER_BYTES
            .checked_add(table_bytes)
            .ok_or_else(|| "LTO pack hash table end overflow".to_string())?;
        if table_end > data_off || data_off > bytes.len() {
            return Err("LTO pack sections out of range".to_string());
        }
        Ok(Self {
            slots: &bytes[HEADER_BYTES..table_end],
            data: &bytes[data_off..],
            count,
            mask: table_len - 1,
        })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.count
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    #[inline]
    pub fn get(&self, key: Key) -> Option<&'a [u8]> {
        if self.count == 0 {
            return None;
        }
        let mut slot = (key.0[0] as usize) & self.mask;
        for _ in 0..=self.mask {
            let base = slot * SLOT_BYTES;
            let entry = &self.slots[base..base + SLOT_BYTES];
            let len_plus_one = read_u32(entry, 24);
            if len_plus_one == 0 {
                return None;
            }
            if read_key(entry, 0) == key {
                let offset = usize::try_from(read_u64(entry, 16)).ok()?;
                let length = (len_plus_one - 1) as usize;
                let end = offset.checked_add(length)?;
                return self.data.get(offset..end);
            }
            slot = (slot + 1) & self.mask;
        }
        None
    }
}

pub fn build_pack(entries: &mut Vec<(Key, Vec<u8>)>) -> Vec<u8> {
    entries.sort_unstable_by_key(|entry| entry.0);
    entries.dedup_by(|a, b| a.0 == b.0);
    let count = entries.len();
    let total_payload: usize = entries.iter().map(|(_, bytes)| bytes.len()).sum();
    let table_len = if count == 0 {
        0
    } else {
        count.saturating_mul(2).next_power_of_two().max(16)
    };
    let table_bytes = table_len * SLOT_BYTES;
    let data_off = HEADER_BYTES + table_bytes;
    let mut out = Vec::with_capacity(data_off + total_payload);
    out.extend_from_slice(&PACK_MAGIC);
    out.extend_from_slice(&PACK_VERSION.to_le_bytes());
    out.extend_from_slice(&u32::try_from(count).expect("pack entry count fits in u32").to_le_bytes());
    out.extend_from_slice(&u32::try_from(table_len).expect("pack table length fits in u32").to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&(data_off as u64).to_le_bytes());
    debug_assert_eq!(out.len(), HEADER_BYTES);
    if table_len > 0 {
        out.resize(data_off, 0);
        let mask = table_len - 1;
        let mut offset = 0u64;
        for (key, bytes) in entries.iter() {
            let len_plus_one = u32::try_from(bytes.len())
                .ok()
                .and_then(|v| v.checked_add(1))
                .expect("pack record fits in u32");
            let mut slot = (key.0[0] as usize) & mask;
            for _ in 0..table_len {
                let base = HEADER_BYTES + slot * SLOT_BYTES;
                if read_u32(&out, base + 24) == 0 {
                    out[base..base + 16].copy_from_slice(&key.to_bytes());
                    out[base + 16..base + 24].copy_from_slice(&offset.to_le_bytes());
                    out[base + 24..base + 28].copy_from_slice(&len_plus_one.to_le_bytes());
                    break;
                }
                slot = (slot + 1) & mask;
            }
            offset = offset.checked_add(bytes.len() as u64).expect("pack data offset fits in u64");
        }
    }
    debug_assert_eq!(out.len(), data_off);
    for (_, bytes) in entries.iter() {
        out.extend_from_slice(bytes);
    }
    out
}

#[inline(always)]
fn read_u32(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes([bytes[offset], bytes[offset + 1], bytes[offset + 2], bytes[offset + 3]])
}

#[inline(always)]
fn read_u64(bytes: &[u8], offset: usize) -> u64 {
    u64::from_le_bytes([
        bytes[offset],
        bytes[offset + 1],
        bytes[offset + 2],
        bytes[offset + 3],
        bytes[offset + 4],
        bytes[offset + 5],
        bytes[offset + 6],
        bytes[offset + 7],
    ])
}

#[inline(always)]
fn read_key(bytes: &[u8], offset: usize) -> Key {
    Key([read_u64(bytes, offset), read_u64(bytes, offset + 8)])
}
