use nanorust_sim_core::{Canary, armed};
use std::borrow::Cow;
use std::fmt;

pub const FRAME_MAGIC: [u8; 4] = *b"NRLZ";
pub const FRAME_HEADER_BYTES: usize = 12;
pub const COMPRESS_MIN_BYTES: usize = 256;
pub const COMPRESS_MAX_RATIO_NUM: u64 = 92;
pub const COMPRESS_MAX_RATIO_DEN: u64 = 100;
pub const FRAME_UNCOMPRESSED_BYTES_MAX: usize = 512 * 1024 * 1024;
pub const ENV_STORE_COMPRESS: &str = "NANORUST_STORE_COMPRESS";

const HASH_LOG: usize = 12;
const HASH_TABLE_ENTRIES: usize = 1 << HASH_LOG;
const MIN_MATCH_BYTES: usize = 4;
const LAST_LITERALS_BYTES: usize = 5;
const MFLIMIT_BYTES: usize = 12;
const ACCEL_SHIFT: u32 = 6;
const HASH_PRIME: u32 = 2_654_435_761;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lz4Error {
    Magic,
    Truncated,
    LengthExceeded(u64),
    LengthMismatch { expected: usize, actual: usize },
    InvalidOffset,
    OutputOverflow,
}

impl fmt::Display for Lz4Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Lz4Error::Magic => write!(f, "invalid lz4 frame magic"),
            Lz4Error::Truncated => write!(f, "truncated lz4 frame"),
            Lz4Error::LengthExceeded(bytes) => write!(f, "lz4 uncompressed length {bytes} exceeds limit"),
            Lz4Error::LengthMismatch { expected, actual } => {
                write!(f, "lz4 uncompressed length mismatch: header {expected}, decoded {actual}")
            }
            Lz4Error::InvalidOffset => write!(f, "invalid lz4 match offset"),
            Lz4Error::OutputOverflow => write!(f, "lz4 output exceeds declared length"),
        }
    }
}

pub fn compression_enabled() -> bool {
    std::env::var(ENV_STORE_COMPRESS).map_or(true, |value| value != "0")
}

#[inline]
pub fn is_frame(bytes: &[u8]) -> bool {
    bytes.len() >= FRAME_MAGIC.len() && bytes[..4] == FRAME_MAGIC
}

pub fn peek_uncompressed_len(header: &[u8]) -> Result<u64, Lz4Error> {
    if header.len() < FRAME_HEADER_BYTES {
        return Err(Lz4Error::Truncated);
    }
    if header[..4] != FRAME_MAGIC {
        return Err(Lz4Error::Magic);
    }
    let len = u64::from_le_bytes(header[4..12].try_into().expect("eight header bytes"));
    if len > FRAME_UNCOMPRESSED_BYTES_MAX as u64 {
        return Err(Lz4Error::LengthExceeded(len));
    }
    Ok(len)
}

#[inline(always)]
unsafe fn read_u32_le_ptr(ptr: *const u8) -> u32 {
    u32::from_le(unsafe { ptr.cast::<u32>().read_unaligned() })
}

#[inline(always)]
unsafe fn read_u64_le_ptr(ptr: *const u8) -> u64 {
    u64::from_le(unsafe { ptr.cast::<u64>().read_unaligned() })
}

#[inline(always)]
fn read_u64_le(input: &[u8], pos: usize) -> u64 {
    let bytes: [u8; 8] = input[pos..pos + 8].try_into().expect("u64 in bounds");
    u64::from_le_bytes(bytes)
}

#[inline(always)]
fn hash4(val: u32) -> usize {
    (val.wrapping_mul(HASH_PRIME) >> (32 - HASH_LOG)) as usize
}

#[inline(always)]
unsafe fn write_length_ptr(dst: *mut u8, mut op: usize, mut len: usize) -> usize {
    while len >= 255 {
        unsafe { *dst.add(op) = 255 };
        op += 1;
        len -= 255;
    }
    unsafe { *dst.add(op) = len as u8 };
    op + 1
}

#[inline(always)]
unsafe fn extend_match_ptr(base: *const u8, mut a: usize, mut b: usize, limit: usize) -> usize {
    let start = b;
    while b + 8 <= limit {
        let diff = unsafe { read_u64_le_ptr(base.add(a)) ^ read_u64_le_ptr(base.add(b)) };
        if diff != 0 {
            return (b - start) + (diff.trailing_zeros() as usize >> 3);
        }
        a += 8;
        b += 8;
    }
    while b < limit && unsafe { *base.add(a) == *base.add(b) } {
        a += 1;
        b += 1;
    }
    b - start
}

#[inline(always)]
fn copy_wild_8(dst: &mut [u8], mut dp: usize, src: &[u8], mut sp: usize, len: usize) {
    let end = dp + len;
    while dp + 8 <= end {
        dst[dp..dp + 8].copy_from_slice(&src[sp..sp + 8]);
        dp += 8;
        sp += 8;
    }
    while dp < end {
        dst[dp] = src[sp];
        dp += 1;
        sp += 1;
    }
}

pub fn max_compressed_len(input_len: usize) -> usize {
    input_len.saturating_add(input_len / 255).saturating_add(16)
}

pub fn compress_block_into(input: &[u8], out: &mut Vec<u8>) {
    if input.is_empty() {
        return;
    }
    let start_out = out.len();
    let max_out = max_compressed_len(input.len());
    out.reserve(max_out);
    let src = input.as_ptr();
    let dst = unsafe { out.as_mut_ptr().add(start_out) };
    let mut op = 0usize;

    if input.len() < MFLIMIT_BYTES {
        let lit_len = input.len();
        unsafe {
            if lit_len >= 15 {
                *dst.add(op) = 0xf0;
                op += 1;
                op = write_length_ptr(dst, op, lit_len - 15);
            } else {
                *dst.add(op) = (lit_len as u8) << 4;
                op += 1;
            }
            std::ptr::copy_nonoverlapping(src, dst.add(op), lit_len);
            op += lit_len;
            debug_assert!(op <= max_out);
            out.set_len(start_out + op);
        }
        return;
    }

    let mflimit = input.len() - MFLIMIT_BYTES;
    let matchlimit = input.len() - LAST_LITERALS_BYTES;
    let mut table = [0u16; HASH_TABLE_ENTRIES];
    table[hash4(unsafe { read_u32_le_ptr(src) })] = 0;

    let mut anchor = 0usize;
    let mut ip = 1usize;

    unsafe {
        while ip <= mflimit {
            let mut search_miss = 1usize << ACCEL_SHIFT;
            let mut cand = 0usize;
            let mut matched = false;
            loop {
                let val = read_u32_le_ptr(src.add(ip));
                let h = hash4(val);
                let prev = *table.get_unchecked(h);
                *table.get_unchecked_mut(h) = ip as u16;
                let dist = (ip as u16).wrapping_sub(prev) as usize;
                if dist > 0 && dist <= ip && read_u32_le_ptr(src.add(ip - dist)) == val {
                    cand = ip - dist;
                    matched = true;
                    break;
                }
                let step = search_miss >> ACCEL_SHIFT;
                search_miss += 1;
                ip += step;
                if ip > mflimit {
                    break;
                }
            }
            if !matched {
                break;
            }
            while ip > anchor && cand > 0 && *src.add(ip - 1) == *src.add(cand - 1) {
                ip -= 1;
                cand -= 1;
            }
            let offset = ip - cand;
            debug_assert!((1..=u16::MAX as usize).contains(&offset));
            let lit_len = ip - anchor;
            let match_extra = extend_match_ptr(src, cand + MIN_MATCH_BYTES, ip + MIN_MATCH_BYTES, matchlimit);
            let match_len = match_extra + MIN_MATCH_BYTES;

            let lit_nibble = lit_len.min(15) as u8;
            let match_nibble = match_extra.min(15) as u8;
            *dst.add(op) = (lit_nibble << 4) | match_nibble;
            op += 1;
            if lit_len >= 15 {
                op = write_length_ptr(dst, op, lit_len - 15);
            }
            std::ptr::copy_nonoverlapping(src.add(anchor), dst.add(op), lit_len);
            op += lit_len;
            dst.add(op).cast::<u16>().write_unaligned((offset as u16).to_le());
            op += 2;
            if match_extra >= 15 {
                op = write_length_ptr(dst, op, match_extra - 15);
            }

            ip += match_len;
            anchor = ip;
            if ip > mflimit {
                break;
            }
            let back = ip - 2;
            *table.get_unchecked_mut(hash4(read_u32_le_ptr(src.add(back)))) = back as u16;
        }

        let tail_len = input.len() - anchor;
        if tail_len > 0 {
            if tail_len >= 15 {
                *dst.add(op) = 0xf0;
                op += 1;
                op = write_length_ptr(dst, op, tail_len - 15);
            } else {
                *dst.add(op) = (tail_len as u8) << 4;
                op += 1;
            }
            std::ptr::copy_nonoverlapping(src.add(anchor), dst.add(op), tail_len);
            op += tail_len;
        }
        debug_assert!(op <= max_out);
        out.set_len(start_out + op);
    }
}

pub fn compress_block(input: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(max_compressed_len(input.len()));
    compress_block_into(input, &mut out);
    out
}

#[inline(always)]
fn copy_match_slice(dst: &mut [u8], op: usize, offset: usize, match_len: usize) {
    let start = op - offset;
    if offset >= match_len {
        if match_len <= 16 {
            let mut d = op;
            let mut s = start;
            let end = op + match_len;
            while d + 8 <= end {
                let word = read_u64_le(dst, s);
                dst[d..d + 8].copy_from_slice(&word.to_le_bytes());
                d += 8;
                s += 8;
            }
            while d < end {
                dst[d] = dst[s];
                d += 1;
                s += 1;
            }
        } else {
            dst.copy_within(start..start + match_len, op);
        }
    } else if offset == 1 {
        let byte = dst[start];
        dst[op..op + match_len].fill(byte);
    } else {
        let mut rem = match_len;
        let mut avail = offset;
        let mut cur = op;
        while rem > 0 {
            let chunk = rem.min(avail);
            dst.copy_within(start..start + chunk, cur);
            cur += chunk;
            rem -= chunk;
            avail += chunk;
        }
    }
}

fn decompress_block_at(input: &[u8], expected_len: usize, start_len: usize, out: &mut Vec<u8>) -> Result<(), Lz4Error> {
    let corrupt_canary = armed(Canary::StoreLz4CorruptLength);
    let limit_len = if corrupt_canary {
        FRAME_UNCOMPRESSED_BYTES_MAX
    } else {
        expected_len
    };
    let max_possible = input.len().saturating_mul(256).saturating_add(256);
    let initial_alloc = limit_len.min(max_possible);
    if out.len() < start_len + initial_alloc {
        out.resize(start_len + initial_alloc, 0);
    }

    let mut op = 0usize;
    let mut ip = 0usize;
    let res = if !corrupt_canary && initial_alloc == limit_len {
        let dst = &mut out[start_len..start_len + limit_len];
        (|| -> Result<(), Lz4Error> {
            while ip < input.len() {
                let token = input[ip];
                ip += 1;
                let mut lit_len = usize::from(token >> 4);
                if lit_len == 15 {
                    loop {
                        if ip >= input.len() {
                            return Err(Lz4Error::Truncated);
                        }
                        let add = usize::from(input[ip]);
                        ip += 1;
                        lit_len = lit_len.checked_add(add).ok_or(Lz4Error::OutputOverflow)?;
                        if add != 255 {
                            break;
                        }
                    }
                }
                let lit_end = ip.checked_add(lit_len).ok_or(Lz4Error::Truncated)?;
                if lit_end > input.len() {
                    return Err(Lz4Error::Truncated);
                }
                let next_op = op.checked_add(lit_len).ok_or(Lz4Error::OutputOverflow)?;
                if next_op > limit_len {
                    return Err(Lz4Error::OutputOverflow);
                }
                if lit_len <= 16 {
                    copy_wild_8(dst, op, input, ip, lit_len);
                } else {
                    dst[op..next_op].copy_from_slice(&input[ip..lit_end]);
                }
                op = next_op;
                ip = lit_end;
                if ip == input.len() {
                    break;
                }
                if ip + 2 > input.len() {
                    return Err(Lz4Error::Truncated);
                }
                let offset = usize::from(u16::from_le_bytes([input[ip], input[ip + 1]]));
                ip += 2;
                if offset == 0 || offset > op {
                    return Err(Lz4Error::InvalidOffset);
                }
                let mut match_len = usize::from(token & 0x0f) + MIN_MATCH_BYTES;
                if (token & 0x0f) == 15 {
                    loop {
                        if ip >= input.len() {
                            return Err(Lz4Error::Truncated);
                        }
                        let add = usize::from(input[ip]);
                        ip += 1;
                        match_len = match_len.checked_add(add).ok_or(Lz4Error::OutputOverflow)?;
                        if add != 255 {
                            break;
                        }
                    }
                }
                let next_op = op.checked_add(match_len).ok_or(Lz4Error::OutputOverflow)?;
                if next_op > limit_len {
                    return Err(Lz4Error::OutputOverflow);
                }
                copy_match_slice(dst, op, offset, match_len);
                op = next_op;
            }
            if op != expected_len {
                return Err(Lz4Error::LengthMismatch {
                    expected: expected_len,
                    actual: op,
                });
            }
            Ok(())
        })()
    } else {
        (|| -> Result<(), Lz4Error> {
            while ip < input.len() {
                let token = input[ip];
                ip += 1;
                let mut lit_len = usize::from(token >> 4);
                if lit_len == 15 {
                    loop {
                        if ip >= input.len() {
                            return Err(Lz4Error::Truncated);
                        }
                        let add = usize::from(input[ip]);
                        ip += 1;
                        lit_len = lit_len.checked_add(add).ok_or(Lz4Error::OutputOverflow)?;
                        if add != 255 {
                            break;
                        }
                    }
                }
                let lit_end = ip.checked_add(lit_len).ok_or(Lz4Error::Truncated)?;
                if lit_end > input.len() {
                    return Err(Lz4Error::Truncated);
                }
                let next_op = op.checked_add(lit_len).ok_or(Lz4Error::OutputOverflow)?;
                if next_op > limit_len {
                    return Err(Lz4Error::OutputOverflow);
                }
                if start_len + next_op > out.len() {
                    let grow = (next_op.saturating_mul(2)).min(limit_len);
                    out.resize(start_len + grow, 0);
                }
                let dst = &mut out[start_len..];
                if lit_len <= 16 {
                    copy_wild_8(dst, op, input, ip, lit_len);
                } else {
                    dst[op..next_op].copy_from_slice(&input[ip..lit_end]);
                }
                op = next_op;
                ip = lit_end;
                if ip == input.len() {
                    break;
                }
                if ip + 2 > input.len() {
                    return Err(Lz4Error::Truncated);
                }
                let offset = usize::from(u16::from_le_bytes([input[ip], input[ip + 1]]));
                ip += 2;
                if offset == 0 || offset > op {
                    return Err(Lz4Error::InvalidOffset);
                }
                let mut match_len = usize::from(token & 0x0f) + MIN_MATCH_BYTES;
                if (token & 0x0f) == 15 {
                    loop {
                        if ip >= input.len() {
                            return Err(Lz4Error::Truncated);
                        }
                        let add = usize::from(input[ip]);
                        ip += 1;
                        match_len = match_len.checked_add(add).ok_or(Lz4Error::OutputOverflow)?;
                        if add != 255 {
                            break;
                        }
                    }
                }
                let next_op = op.checked_add(match_len).ok_or(Lz4Error::OutputOverflow)?;
                if next_op > limit_len {
                    return Err(Lz4Error::OutputOverflow);
                }
                if start_len + next_op > out.len() {
                    let grow = (next_op.saturating_mul(2)).min(limit_len);
                    out.resize(start_len + grow, 0);
                }
                copy_match_slice(&mut out[start_len..], op, offset, match_len);
                op = next_op;
            }
            if op != expected_len && !corrupt_canary {
                return Err(Lz4Error::LengthMismatch {
                    expected: expected_len,
                    actual: op,
                });
            }
            Ok(())
        })()
    };

    if res.is_err() {
        out.truncate(start_len);
        return res;
    }
    out.truncate(start_len + op);
    Ok(())
}

pub fn decompress_block_into(input: &[u8], expected_len: usize, out: &mut Vec<u8>) -> Result<(), Lz4Error> {
    let start_len = out.len();
    decompress_block_at(input, expected_len, start_len, out)
}

pub fn decompress_block(input: &[u8], expected_len: usize) -> Result<Vec<u8>, Lz4Error> {
    if expected_len > FRAME_UNCOMPRESSED_BYTES_MAX {
        return Err(Lz4Error::LengthExceeded(expected_len as u64));
    }
    let cap = expected_len.min(input.len().saturating_mul(256).saturating_add(256));
    let mut out = Vec::with_capacity(cap);
    decompress_block_at(input, expected_len, 0, &mut out)?;
    Ok(out)
}

pub fn compress_frame(input: &[u8]) -> Vec<u8> {
    assert!(input.len() <= FRAME_UNCOMPRESSED_BYTES_MAX);
    let mut out = Vec::with_capacity(FRAME_HEADER_BYTES + max_compressed_len(input.len()));
    out.extend_from_slice(&FRAME_MAGIC);
    out.extend_from_slice(&(input.len() as u64).to_le_bytes());
    compress_block_into(input, &mut out);
    out
}

pub fn decompress_frame_into(frame: &[u8], out: &mut Vec<u8>) -> Result<usize, Lz4Error> {
    let expected = peek_uncompressed_len(frame)?;
    let expected_usize = usize::try_from(expected).map_err(|_| Lz4Error::LengthExceeded(expected))?;
    let payload = &frame[FRAME_HEADER_BYTES..];
    let before = out.len();
    decompress_block_into(payload, expected_usize, out)?;
    Ok(out.len() - before)
}

pub fn decompress_frame(frame: &[u8]) -> Result<Vec<u8>, Lz4Error> {
    let expected = peek_uncompressed_len(frame)?;
    let expected_usize = usize::try_from(expected).map_err(|_| Lz4Error::LengthExceeded(expected))?;
    decompress_block(&frame[FRAME_HEADER_BYTES..], expected_usize)
}

pub fn maybe_compress_with_enabled(input: &[u8], enabled: bool) -> Cow<'_, [u8]> {
    let must_frame = is_frame(input);
    if !enabled && !must_frame {
        return Cow::Borrowed(input);
    }
    if input.len() > FRAME_UNCOMPRESSED_BYTES_MAX {
        return Cow::Borrowed(input);
    }
    if !must_frame && input.len() < COMPRESS_MIN_BYTES {
        return Cow::Borrowed(input);
    }
    let framed = compress_frame(input);
    if !must_frame
        && (framed.len() as u64).saturating_mul(COMPRESS_MAX_RATIO_DEN) >= (input.len() as u64).saturating_mul(COMPRESS_MAX_RATIO_NUM)
    {
        return Cow::Borrowed(input);
    }
    Cow::Owned(framed)
}

pub fn maybe_compress(input: &[u8]) -> Cow<'_, [u8]> {
    maybe_compress_with_enabled(input, compression_enabled())
}

pub fn maybe_decompress(bytes: &[u8]) -> Result<Cow<'_, [u8]>, Lz4Error> {
    if is_frame(bytes) {
        decompress_frame(bytes).map(Cow::Owned)
    } else {
        Ok(Cow::Borrowed(bytes))
    }
}
