pub const SECTION: &[u8] = b".nanorust.fnid";
const MAGIC: u32 = u32::from_le_bytes(*b"NRID");
const VERSION: u32 = 1;
const KEY_BYTES: usize = 16;
const ENTRY_FIXED_BYTES: usize = 2 * KEY_BYTES + 4;

fn take<'a>(bytes: &'a [u8], at: &mut usize, count: usize) -> Option<&'a [u8]> {
    let end = at.checked_add(count)?;
    let slice = bytes.get(*at..end)?;
    *at = end;
    Some(slice)
}

fn word(bytes: &[u8], at: &mut usize) -> Option<u32> {
    Some(u32::from_le_bytes(take(bytes, at, 4)?.try_into().ok()?))
}

pub fn decode(bytes: &[u8]) -> Option<Vec<(&[u8], [u8; KEY_BYTES])>> {
    let mut at = 0usize;
    if word(bytes, &mut at)? != MAGIC || word(bytes, &mut at)? != VERSION {
        return None;
    }
    let count = word(bytes, &mut at)? as usize;
    if count.checked_mul(ENTRY_FIXED_BYTES)? > bytes.len() {
        return None;
    }
    let mut entries = Vec::with_capacity(count);
    for _ in 0..count {
        take(bytes, &mut at, KEY_BYTES)?;
        let link: [u8; KEY_BYTES] = take(bytes, &mut at, KEY_BYTES)?.try_into().ok()?;
        let length = word(bytes, &mut at)? as usize;
        entries.push((take(bytes, &mut at, length)?, link));
    }
    if at != bytes.len() {
        return None;
    }
    Some(entries)
}
