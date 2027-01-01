use crate::lz4;
use crate::remote::constant_time_eq;
use crate::sha256::{DIGEST_BYTES, Digest, Sha256};
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufWriter, Read, Write};
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::Instant;

pub const DELTA_MAGIC: &[u8; 8] = b"NRBD0001";
pub const DELTA_HEADER_BYTES: usize = 108;
pub const STRIPE_ENTRY_BYTES: usize = 20;
pub const MIN_STRIPE_SIZE: u32 = 64 * 1024;
pub const DEFAULT_STRIPE_SIZE: u32 = 1024 * 1024;
pub const MAX_STRIPE_SIZE: u32 = 16 * 1024 * 1024;
pub const DEFAULT_OVERLAP_BYTES: u32 = 1024 * 1024;
pub const MAX_OVERLAP_BYTES: u32 = 16 * 1024 * 1024;
pub const MAX_DELTA_TARGET_BYTES: u64 = 4 * 1024 * 1024 * 1024;
pub const MAX_DELTA_STRIPES: u32 = 65_536;
pub const DEFAULT_MAX_THREADS: usize = 8;

const ANCHOR_BYTES: usize = 16;
const MIN_PREDICTED_MATCH_BYTES: usize = 8;
const OP_LITERAL: u8 = 0;
const OP_COPY_ABS: u8 = 1;
const OP_COPY_REL: u8 = 2;
const EMPTY_SLOT: u32 = u32::MAX;
const PREAD_CHUNK_BYTES: usize = 512 * 1024;
const PREAD_PARALLEL_MIN_BYTES: u64 = 2 * 1024 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum StripeMode {
    CopyIdentical = 0,
    DeltaLz4 = 1,
    RawLz4 = 2,
    RawUncompressed = 3,
}

impl StripeMode {
    fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::CopyIdentical),
            1 => Some(Self::DeltaLz4),
            2 => Some(Self::RawLz4),
            3 => Some(Self::RawUncompressed),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeltaHeader {
    pub base_digest: Digest,
    pub target_digest: Digest,
    pub base_size: u64,
    pub target_size: u64,
    pub stripe_size: u32,
    pub overlap_bytes: u32,
    pub stripe_count: u32,
    pub flags: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StripeEntry {
    pub mode: StripeMode,
    pub payload_len: u32,
    pub raw_len: u32,
    pub base_offset: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeltaEncodeOptions {
    pub stripe_size: u32,
    pub overlap_bytes: u32,
    pub max_threads: usize,
}

impl Default for DeltaEncodeOptions {
    fn default() -> Self {
        Self {
            stripe_size: DEFAULT_STRIPE_SIZE,
            overlap_bytes: DEFAULT_OVERLAP_BYTES,
            max_threads: DEFAULT_MAX_THREADS,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeltaDecodeOptions {
    pub max_threads: usize,
}

impl Default for DeltaDecodeOptions {
    fn default() -> Self {
        Self {
            max_threads: DEFAULT_MAX_THREADS,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaStats {
    pub base_digest: Digest,
    pub target_digest: Digest,
    pub delta_digest: Digest,
    pub base_size: u64,
    pub target_size: u64,
    pub delta_size: u64,
    pub stripe_count: u32,
    pub identical_stripes: u32,
    pub elapsed_ms: u64,
}

#[derive(Debug)]
pub enum DeltaError {
    InvalidHeader(String),
    InvalidOptions(String),
    BaseSizeMismatch { expected: u64, actual: u64 },
    BaseDigestMismatch { expected: Digest, actual: Digest },
    TargetSizeMismatch { expected: u64, actual: u64 },
    TargetDigestMismatch { expected: Digest, actual: Digest },
    CorruptStripe { stripe_index: u32, message: String },
    Io(io::Error),
}

impl From<io::Error> for DeltaError {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}

impl fmt::Display for DeltaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidHeader(msg) => write!(f, "invalid delta header: {msg}"),
            Self::InvalidOptions(msg) => write!(f, "invalid delta options: {msg}"),
            Self::BaseSizeMismatch { expected, actual } => {
                write!(f, "base size mismatch: expected {expected}, got {actual}")
            }
            Self::BaseDigestMismatch { expected, actual } => {
                write!(f, "base digest mismatch: expected {expected}, got {actual}")
            }
            Self::TargetSizeMismatch { expected, actual } => {
                write!(f, "target size mismatch: expected {expected}, got {actual}")
            }
            Self::TargetDigestMismatch { expected, actual } => {
                write!(f, "target digest mismatch: expected {expected}, got {actual}")
            }
            Self::CorruptStripe { stripe_index, message } => {
                write!(f, "corrupt delta stripe {stripe_index}: {message}")
            }
            Self::Io(err) => write!(f, "delta io error: {err}"),
        }
    }
}

pub fn read_exact_at_portable(file: &File, buf: &mut [u8], offset: u64) -> io::Result<()> {
    #[cfg(unix)]
    {
        std::os::unix::fs::FileExt::read_exact_at(file, buf, offset)
    }
    #[cfg(not(unix))]
    {
        use std::io::Seek as _;
        let mut clone = file.try_clone()?;
        clone.seek(io::SeekFrom::Start(offset))?;
        clone.read_exact(buf)
    }
}

pub fn write_all_at_portable(file: &File, buf: &[u8], offset: u64) -> io::Result<()> {
    #[cfg(unix)]
    {
        std::os::unix::fs::FileExt::write_all_at(file, buf, offset)
    }
    #[cfg(not(unix))]
    {
        use std::io::Seek as _;
        let mut clone = file.try_clone()?;
        clone.seek(io::SeekFrom::Start(offset))?;
        clone.write_all(buf)
    }
}

pub fn hash_file_parallel_pread(file: &File, total_len: u64, max_threads: usize) -> io::Result<Digest> {
    if total_len == 0 {
        return Ok(Sha256::new().finish());
    }
    let chunk_size = PREAD_CHUNK_BYTES as u64;
    let chunk_count = total_len.div_ceil(chunk_size) as usize;
    let available = std::thread::available_parallelism().map_or(1, usize::from);
    let workers = max_threads.min(available).min(chunk_count).max(1);
    if total_len < PREAD_PARALLEL_MIN_BYTES || workers <= 1 {
        let mut hasher = Sha256::new();
        let mut buf = vec![0u8; PREAD_CHUNK_BYTES];
        let mut offset = 0u64;
        while offset < total_len {
            let take = (total_len - offset).min(chunk_size) as usize;
            read_exact_at_portable(file, &mut buf[..take], offset)?;
            hasher.update(&buf[..take]);
            offset += take as u64;
        }
        return Ok(hasher.finish());
    }

    struct PreadRingSlot {
        state: Mutex<(usize, Option<Vec<u8>>)>,
        cv: std::sync::Condvar,
    }

    let ring_len = workers.saturating_mul(2).min(chunk_count).max(2);
    let ring: Vec<PreadRingSlot> = (0..ring_len)
        .map(|slot_idx| PreadRingSlot {
            state: Mutex::new((slot_idx, None)),
            cv: std::sync::Condvar::new(),
        })
        .collect();
    let free_bufs: Mutex<Vec<Vec<u8>>> = Mutex::new((0..ring_len).map(|_| vec![0u8; PREAD_CHUNK_BYTES]).collect());
    let next_idx = AtomicUsize::new(0);
    let failed = AtomicBool::new(false);
    let first_err: Mutex<Option<io::Error>> = Mutex::new(None);
    let mut hasher = Sha256::new();

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    if failed.load(Ordering::Relaxed) {
                        break;
                    }
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= chunk_count {
                        break;
                    }
                    let start = (idx as u64) * chunk_size;
                    let take = (total_len - start).min(chunk_size) as usize;
                    let mut buf = {
                        let mut pool = free_bufs.lock().unwrap_or_else(|p| p.into_inner());
                        pool.pop().unwrap_or_else(|| vec![0u8; PREAD_CHUNK_BYTES])
                    };
                    buf.resize(take, 0);
                    if let Err(err) = read_exact_at_portable(file, &mut buf, start) {
                        let mut guard = first_err.lock().unwrap_or_else(|p| p.into_inner());
                        if guard.is_none() {
                            *guard = Some(err);
                        }
                        failed.store(true, Ordering::Relaxed);
                        for slot in &ring {
                            let _guard = slot.state.lock().unwrap_or_else(|p| p.into_inner());
                            slot.cv.notify_all();
                        }
                        return;
                    }
                    let slot = &ring[idx % ring_len];
                    let mut guard = slot.state.lock().unwrap_or_else(|p| p.into_inner());
                    while (guard.0 != idx || guard.1.is_some()) && !failed.load(Ordering::Relaxed) {
                        guard = slot.cv.wait(guard).unwrap_or_else(|p| p.into_inner());
                    }
                    if failed.load(Ordering::Relaxed) {
                        return;
                    }
                    guard.1 = Some(buf);
                    slot.cv.notify_all();
                }
            });
        }

        for expected in 0..chunk_count {
            let slot = &ring[expected % ring_len];
            let mut guard = slot.state.lock().unwrap_or_else(|p| p.into_inner());
            while (guard.0 != expected || guard.1.is_none()) && !failed.load(Ordering::Relaxed) {
                guard = slot.cv.wait(guard).unwrap_or_else(|p| p.into_inner());
            }
            if failed.load(Ordering::Relaxed) {
                return;
            }
            let mut buf = guard.1.take().expect("ring slot populated");
            guard.0 = expected + ring_len;
            slot.cv.notify_all();
            drop(guard);
            hasher.update(&buf);
            buf.resize(PREAD_CHUNK_BYTES, 0);
            free_bufs.lock().unwrap_or_else(|p| p.into_inner()).push(buf);
        }
    });

    if let Some(err) = first_err.into_inner().unwrap_or_else(|p| p.into_inner()) {
        return Err(err);
    }
    Ok(hasher.finish())
}

fn merge_merkle_level(nodes: &[Digest]) -> Digest {
    if nodes.is_empty() {
        return Sha256::new().finish();
    }
    if nodes.len() == 1 {
        return nodes[0];
    }
    let left_len = 1usize << (usize::BITS - 1 - (nodes.len() - 1).leading_zeros());
    let left = merge_merkle_level(&nodes[..left_len]);
    let right = merge_merkle_level(&nodes[left_len..]);
    let mut hasher = Sha256::new();
    hasher.field("nr-merkle-node-v1", &[]);
    hasher.field("left", &left.0);
    hasher.field("right", &right.0);
    hasher.finish()
}

pub fn hash_file_striped_parallel_pread(
    file: &File,
    total_len: u64,
    stripe_bytes: u64,
    max_threads: usize,
) -> io::Result<(Digest, Vec<Digest>)> {
    assert!(stripe_bytes >= MIN_STRIPE_SIZE as u64);
    if total_len == 0 {
        let empty = Sha256::new().finish();
        return Ok((empty, Vec::new()));
    }
    let stripe_count = total_len.div_ceil(stripe_bytes) as usize;
    let available = std::thread::available_parallelism().map_or(1, usize::from);
    let workers = max_threads.min(available).min(stripe_count).max(1);
    let next_idx = AtomicUsize::new(0);
    let failed = AtomicBool::new(false);
    let first_err: Mutex<Option<io::Error>> = Mutex::new(None);
    let out: Vec<Mutex<Digest>> = (0..stripe_count).map(|_| Mutex::new(Digest([0u8; DIGEST_BYTES]))).collect();

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let mut buf = vec![0u8; PREAD_CHUNK_BYTES];
                loop {
                    if failed.load(Ordering::Relaxed) {
                        break;
                    }
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= stripe_count {
                        break;
                    }
                    let start = (idx as u64) * stripe_bytes;
                    let end = (start + stripe_bytes).min(total_len);
                    let mut hasher = Sha256::new();
                    hasher.field("nr-merkle-leaf-v1", &start.to_le_bytes());
                    let mut pos = start;
                    while pos < end {
                        let take = (end - pos).min(buf.len() as u64) as usize;
                        if let Err(err) = read_exact_at_portable(file, &mut buf[..take], pos) {
                            let mut guard = first_err.lock().unwrap_or_else(|p| p.into_inner());
                            if guard.is_none() {
                                *guard = Some(err);
                            }
                            failed.store(true, Ordering::Relaxed);
                            return;
                        }
                        hasher.update(&buf[..take]);
                        pos += take as u64;
                    }
                    *out[idx].lock().unwrap_or_else(|p| p.into_inner()) = hasher.finish();
                }
            });
        }
    });

    if let Some(err) = first_err.into_inner().unwrap_or_else(|p| p.into_inner()) {
        return Err(err);
    }
    let leaves: Vec<Digest> = out
        .into_iter()
        .map(|slot| slot.into_inner().unwrap_or_else(|p| p.into_inner()))
        .collect();
    let root = merge_merkle_level(&leaves);
    Ok((root, leaves))
}

fn header_tag(prefix: &[u8; 104]) -> [u8; 4] {
    let digest = crate::sha256::digest(prefix);
    [digest.0[0], digest.0[1], digest.0[2], digest.0[3]]
}

pub fn encode_header(header: &DeltaHeader) -> [u8; DELTA_HEADER_BYTES] {
    let mut prefix = [0u8; 104];
    prefix[0..8].copy_from_slice(DELTA_MAGIC);
    prefix[8..40].copy_from_slice(&header.base_digest.0);
    prefix[40..72].copy_from_slice(&header.target_digest.0);
    prefix[72..80].copy_from_slice(&header.base_size.to_le_bytes());
    prefix[80..88].copy_from_slice(&header.target_size.to_le_bytes());
    prefix[88..92].copy_from_slice(&header.stripe_size.to_le_bytes());
    prefix[92..96].copy_from_slice(&header.overlap_bytes.to_le_bytes());
    prefix[96..100].copy_from_slice(&header.stripe_count.to_le_bytes());
    prefix[100..104].copy_from_slice(&header.flags.to_le_bytes());
    let tag = header_tag(&prefix);
    let mut out = [0u8; DELTA_HEADER_BYTES];
    out[0..104].copy_from_slice(&prefix);
    out[104..108].copy_from_slice(&tag);
    out
}

pub fn decode_header(bytes: &[u8]) -> Result<DeltaHeader, DeltaError> {
    if bytes.len() < DELTA_HEADER_BYTES {
        return Err(DeltaError::InvalidHeader(format!("header too short: {} bytes", bytes.len())));
    }
    if &bytes[0..8] != DELTA_MAGIC {
        return Err(DeltaError::InvalidHeader("magic mismatch (expected NRBD0001)".to_string()));
    }
    let prefix: [u8; 104] = bytes[0..104].try_into().expect("header prefix length");
    let expected_tag = header_tag(&prefix);
    if !constant_time_eq(&bytes[104..108], &expected_tag) {
        return Err(DeltaError::InvalidHeader("header integrity tag mismatch".to_string()));
    }
    let header = DeltaHeader {
        base_digest: Digest(bytes[8..40].try_into().expect("base digest bytes")),
        target_digest: Digest(bytes[40..72].try_into().expect("target digest bytes")),
        base_size: u64::from_le_bytes(bytes[72..80].try_into().expect("base_size bytes")),
        target_size: u64::from_le_bytes(bytes[80..88].try_into().expect("target_size bytes")),
        stripe_size: u32::from_le_bytes(bytes[88..92].try_into().expect("stripe_size bytes")),
        overlap_bytes: u32::from_le_bytes(bytes[92..96].try_into().expect("overlap bytes")),
        stripe_count: u32::from_le_bytes(bytes[96..100].try_into().expect("stripe_count bytes")),
        flags: u32::from_le_bytes(bytes[100..104].try_into().expect("flags bytes")),
    };
    validate_header(&header)?;
    Ok(header)
}

pub fn validate_header(header: &DeltaHeader) -> Result<(), DeltaError> {
    if header.flags != 0 {
        return Err(DeltaError::InvalidHeader(format!("unsupported flags {}", header.flags)));
    }
    if header.target_size > MAX_DELTA_TARGET_BYTES || header.base_size > MAX_DELTA_TARGET_BYTES {
        return Err(DeltaError::InvalidHeader("size exceeds maximum".to_string()));
    }
    if !(MIN_STRIPE_SIZE..=MAX_STRIPE_SIZE).contains(&header.stripe_size) {
        return Err(DeltaError::InvalidHeader(format!(
            "stripe_size {} out of bounds",
            header.stripe_size
        )));
    }
    if header.overlap_bytes > MAX_OVERLAP_BYTES {
        return Err(DeltaError::InvalidHeader(format!(
            "overlap_bytes {} exceeds maximum",
            header.overlap_bytes
        )));
    }
    let expected = if header.target_size == 0 {
        0u64
    } else {
        header.target_size.div_ceil(u64::from(header.stripe_size))
    };
    if expected > u64::from(MAX_DELTA_STRIPES) || expected != u64::from(header.stripe_count) {
        return Err(DeltaError::InvalidHeader(format!(
            "stripe_count {} does not match expected {expected}",
            header.stripe_count
        )));
    }
    Ok(())
}

fn validate_options(opts: DeltaEncodeOptions) -> Result<(), DeltaError> {
    if !(MIN_STRIPE_SIZE..=MAX_STRIPE_SIZE).contains(&opts.stripe_size) {
        return Err(DeltaError::InvalidOptions(format!(
            "stripe_size {} out of bounds ({MIN_STRIPE_SIZE}..={MAX_STRIPE_SIZE})",
            opts.stripe_size
        )));
    }
    if opts.overlap_bytes > MAX_OVERLAP_BYTES {
        return Err(DeltaError::InvalidOptions(format!(
            "overlap_bytes {} exceeds {MAX_OVERLAP_BYTES}",
            opts.overlap_bytes
        )));
    }
    if opts.max_threads == 0 {
        return Err(DeltaError::InvalidOptions("max_threads must be >= 1".to_string()));
    }
    Ok(())
}

pub fn stripe_reference_window(stripe_index: u32, stripe_size: u32, overlap_bytes: u32, base_size: u64) -> (u64, u64) {
    let start = u64::from(stripe_index).saturating_mul(u64::from(stripe_size));
    let end = start.saturating_add(u64::from(stripe_size));
    let ref_start = start.saturating_sub(u64::from(overlap_bytes)).min(base_size);
    let ref_end = end.saturating_add(u64::from(overlap_bytes)).min(base_size);
    (ref_start, ref_end)
}

#[inline(always)]
fn read_u64_le(bytes: &[u8], pos: usize) -> u64 {
    let arr: [u8; 8] = bytes[pos..pos + 8].try_into().expect("u64 slice in bounds");
    u64::from_le_bytes(arr)
}

#[inline(always)]
fn hash16(bytes: &[u8], pos: usize) -> u64 {
    let lo = read_u64_le(bytes, pos);
    let hi = read_u64_le(bytes, pos + 8);
    let mut x = lo.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ hi.rotate_left(29);
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^ (x >> 27)
}

#[inline(always)]
fn common_prefix_len(a: &[u8], mut ai: usize, b: &[u8], mut bi: usize) -> usize {
    let start = ai;
    let max_len = (a.len() - ai).min(b.len() - bi);
    let end = ai + max_len;
    while ai + 8 <= end {
        let diff = read_u64_le(a, ai) ^ read_u64_le(b, bi);
        if diff != 0 {
            return (ai - start) + (diff.trailing_zeros() as usize >> 3);
        }
        ai += 8;
        bi += 8;
    }
    while ai < end && a[ai] == b[bi] {
        ai += 1;
        bi += 1;
    }
    ai - start
}

fn push_varint(out: &mut Vec<u8>, mut value: u32) {
    while value >= 0x80 {
        out.push(((value & 0x7f) as u8) | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

fn read_varint(input: &[u8], cursor: &mut usize) -> Option<u32> {
    let mut result = 0u32;
    let mut shift = 0u32;
    for _ in 0..5 {
        let byte = *input.get(*cursor)?;
        *cursor += 1;
        let low = u32::from(byte & 0x7f);
        if shift == 28 && low > 0x0f {
            return None;
        }
        result |= low << shift;
        if (byte & 0x80) == 0 {
            return Some(result);
        }
        shift += 7;
    }
    None
}

struct EncodedStripe {
    entry: StripeEntry,
    payload: Vec<u8>,
}

fn encode_delta_ops(base_win: &[u8], target: &[u8], initial_delta: isize) -> (Vec<u8>, Option<usize>) {
    let mut ops = Vec::with_capacity(target.len() / 8 + 64);
    if base_win.len() < ANCHOR_BYTES {
        if !target.is_empty() {
            ops.push(OP_LITERAL);
            push_varint(&mut ops, target.len() as u32);
            ops.extend_from_slice(target);
        }
        return (ops, None);
    }

    let stride = if base_win.len() > 8 * 1024 * 1024 { 16usize } else { 8usize };
    let sample_count = (base_win.len() - ANCHOR_BYTES) / stride + 1;
    let table_len = (sample_count.saturating_mul(2)).next_power_of_two().clamp(1024, 1 << 20);
    let mask = table_len - 1;
    let mut table = vec![[EMPTY_SLOT; 2]; table_len];
    let mut b_idx = 0usize;
    while b_idx + ANCHOR_BYTES <= base_win.len() {
        let slot = (hash16(base_win, b_idx) as usize) & mask;
        let prev = table[slot][0];
        table[slot][1] = prev;
        table[slot][0] = b_idx as u32;
        b_idx += stride;
    }

    let mut t_pos = 0usize;
    let mut lit_start = 0usize;
    let mut b_cursor = 0usize;
    let mut last_delta = initial_delta;
    let mut single_copy: Option<(usize, usize)> = None;
    let mut op_count = 0usize;

    while t_pos < target.len() {
        let mut found: Option<(usize, usize, usize)> = None;

        let pred = t_pos as isize + last_delta;
        if pred >= 0 {
            let bp = pred as usize;
            if bp + MIN_PREDICTED_MATCH_BYTES <= base_win.len()
                && t_pos + MIN_PREDICTED_MATCH_BYTES <= target.len()
                && read_u64_le(base_win, bp) == read_u64_le(target, t_pos)
            {
                let mut ts = t_pos;
                let mut bs = bp;
                while ts > lit_start && bs > 0 && target[ts - 1] == base_win[bs - 1] {
                    ts -= 1;
                    bs -= 1;
                }
                let fwd = common_prefix_len(target, t_pos + 8, base_win, bp + 8);
                let total = (t_pos - ts) + 8 + fwd;
                found = Some((ts, bs, total));
            }
        }

        if found.is_none() && t_pos + ANCHOR_BYTES <= target.len() {
            let slot = (hash16(target, t_pos) as usize) & mask;
            let mut best: Option<(usize, usize, usize)> = None;
            for cand in table[slot] {
                if cand == EMPTY_SLOT {
                    continue;
                }
                let bp = cand as usize;
                if read_u64_le(base_win, bp) != read_u64_le(target, t_pos)
                    || read_u64_le(base_win, bp + 8) != read_u64_le(target, t_pos + 8)
                {
                    continue;
                }
                let mut ts = t_pos;
                let mut bs = bp;
                while ts > lit_start && bs > 0 && target[ts - 1] == base_win[bs - 1] {
                    ts -= 1;
                    bs -= 1;
                }
                let fwd = common_prefix_len(target, t_pos + ANCHOR_BYTES, base_win, bp + ANCHOR_BYTES);
                let total = (t_pos - ts) + ANCHOR_BYTES + fwd;
                if best.is_none_or(|(_, _, prev_len)| total > prev_len) {
                    best = Some((ts, bs, total));
                }
            }
            if let Some((ts, bs, total)) = best {
                last_delta = bs as isize - ts as isize;
                found = Some((ts, bs, total));
            }
        }

        if let Some((ts, bs, match_len)) = found {
            if ts > lit_start {
                let lit_len = ts - lit_start;
                ops.push(OP_LITERAL);
                push_varint(&mut ops, lit_len as u32);
                ops.extend_from_slice(&target[lit_start..ts]);
                op_count += 1;
            }
            if op_count == 0 && ts == 0 && match_len == target.len() {
                single_copy = Some((bs, match_len));
            }
            if bs >= b_cursor && (bs - b_cursor) <= 65_535 {
                ops.push(OP_COPY_REL);
                push_varint(&mut ops, (bs - b_cursor) as u32);
                push_varint(&mut ops, match_len as u32);
            } else {
                ops.push(OP_COPY_ABS);
                push_varint(&mut ops, bs as u32);
                push_varint(&mut ops, match_len as u32);
            }
            op_count += 1;
            b_cursor = bs + match_len;
            t_pos = ts + match_len;
            lit_start = t_pos;
        } else {
            t_pos += 1;
        }
    }

    if lit_start < target.len() {
        let lit_len = target.len() - lit_start;
        ops.push(OP_LITERAL);
        push_varint(&mut ops, lit_len as u32);
        ops.extend_from_slice(&target[lit_start..]);
    }

    let full_copy = single_copy.and_then(|(bs, len)| (len == target.len() && op_count == 1).then_some(bs));
    (ops, full_copy)
}

fn encode_one_stripe(
    stripe_index: u32,
    stripe_size: u32,
    overlap_bytes: u32,
    base_size: u64,
    base_win: &[u8],
    ref_start: u64,
    target: &[u8],
) -> EncodedStripe {
    let start = u64::from(stripe_index).saturating_mul(u64::from(stripe_size));
    let raw_len = target.len() as u32;
    if start >= ref_start {
        let rel = (start - ref_start) as usize;
        if rel + target.len() <= base_win.len() && base_win[rel..rel + target.len()] == *target {
            return EncodedStripe {
                entry: StripeEntry {
                    mode: StripeMode::CopyIdentical,
                    payload_len: 0,
                    raw_len,
                    base_offset: start,
                },
                payload: Vec::new(),
            };
        }
    }

    let initial_delta = if start >= ref_start {
        (start - ref_start) as isize
    } else {
        -((ref_start - start) as isize)
    };
    let (ops, full_copy) = encode_delta_ops(base_win, target, initial_delta);
    if let Some(rel_off) = full_copy {
        return EncodedStripe {
            entry: StripeEntry {
                mode: StripeMode::CopyIdentical,
                payload_len: 0,
                raw_len,
                base_offset: ref_start + rel_off as u64,
            },
            payload: Vec::new(),
        };
    }

    let mut delta_payload = Vec::with_capacity(4 + ops.len());
    delta_payload.extend_from_slice(&(ops.len() as u32).to_le_bytes());
    let delta_compressed = lz4::compress_block(&ops);
    delta_payload.extend_from_slice(&delta_compressed);

    let raw_compressed = lz4::compress_block(target);
    let _ = overlap_bytes;
    let _ = base_size;

    if delta_payload.len() <= raw_compressed.len() && delta_payload.len() < target.len() {
        return EncodedStripe {
            entry: StripeEntry {
                mode: StripeMode::DeltaLz4,
                payload_len: delta_payload.len() as u32,
                raw_len,
                base_offset: ref_start,
            },
            payload: delta_payload,
        };
    }
    if raw_compressed.len() < target.len() {
        return EncodedStripe {
            entry: StripeEntry {
                mode: StripeMode::RawLz4,
                payload_len: raw_compressed.len() as u32,
                raw_len,
                base_offset: 0,
            },
            payload: raw_compressed,
        };
    }
    EncodedStripe {
        entry: StripeEntry {
            mode: StripeMode::RawUncompressed,
            payload_len: raw_len,
            raw_len,
            base_offset: 0,
        },
        payload: target.to_vec(),
    }
}

fn decode_delta_ops(stripe_index: u32, base_win: &[u8], ops: &[u8], expected_len: usize) -> Result<Vec<u8>, DeltaError> {
    let mut out = Vec::with_capacity(expected_len);
    let mut cursor = 0usize;
    let mut b_cursor = 0usize;
    while cursor < ops.len() {
        let tag = ops[cursor];
        cursor += 1;
        match tag {
            OP_LITERAL => {
                let len = read_varint(ops, &mut cursor).ok_or_else(|| DeltaError::CorruptStripe {
                    stripe_index,
                    message: "truncated literal length".to_string(),
                })? as usize;
                let end = cursor.checked_add(len).ok_or_else(|| DeltaError::CorruptStripe {
                    stripe_index,
                    message: "literal length overflow".to_string(),
                })?;
                if end > ops.len() || out.len().saturating_add(len) > expected_len {
                    return Err(DeltaError::CorruptStripe {
                        stripe_index,
                        message: "literal out of bounds".to_string(),
                    });
                }
                out.extend_from_slice(&ops[cursor..end]);
                cursor = end;
            }
            OP_COPY_ABS => {
                let b_off = read_varint(ops, &mut cursor).ok_or_else(|| DeltaError::CorruptStripe {
                    stripe_index,
                    message: "truncated copy_abs offset".to_string(),
                })? as usize;
                let len = read_varint(ops, &mut cursor).ok_or_else(|| DeltaError::CorruptStripe {
                    stripe_index,
                    message: "truncated copy_abs length".to_string(),
                })? as usize;
                let b_end = b_off.checked_add(len).ok_or_else(|| DeltaError::CorruptStripe {
                    stripe_index,
                    message: "copy_abs overflow".to_string(),
                })?;
                if b_end > base_win.len() || out.len().saturating_add(len) > expected_len {
                    return Err(DeltaError::CorruptStripe {
                        stripe_index,
                        message: "copy_abs out of bounds".to_string(),
                    });
                }
                out.extend_from_slice(&base_win[b_off..b_end]);
                b_cursor = b_end;
            }
            OP_COPY_REL => {
                let skip = read_varint(ops, &mut cursor).ok_or_else(|| DeltaError::CorruptStripe {
                    stripe_index,
                    message: "truncated copy_rel skip".to_string(),
                })? as usize;
                let len = read_varint(ops, &mut cursor).ok_or_else(|| DeltaError::CorruptStripe {
                    stripe_index,
                    message: "truncated copy_rel length".to_string(),
                })? as usize;
                let b_off = b_cursor.checked_add(skip).ok_or_else(|| DeltaError::CorruptStripe {
                    stripe_index,
                    message: "copy_rel offset overflow".to_string(),
                })?;
                let b_end = b_off.checked_add(len).ok_or_else(|| DeltaError::CorruptStripe {
                    stripe_index,
                    message: "copy_rel end overflow".to_string(),
                })?;
                if b_end > base_win.len() || out.len().saturating_add(len) > expected_len {
                    return Err(DeltaError::CorruptStripe {
                        stripe_index,
                        message: "copy_rel out of bounds".to_string(),
                    });
                }
                out.extend_from_slice(&base_win[b_off..b_end]);
                b_cursor = b_end;
            }
            other => {
                return Err(DeltaError::CorruptStripe {
                    stripe_index,
                    message: format!("unknown delta op {other}"),
                });
            }
        }
    }
    if out.len() != expected_len {
        return Err(DeltaError::CorruptStripe {
            stripe_index,
            message: format!("reconstructed length {} != expected {expected_len}", out.len()),
        });
    }
    Ok(out)
}

fn decode_one_stripe(stripe_index: u32, entry: StripeEntry, payload: &[u8], base_win: &[u8]) -> Result<Vec<u8>, DeltaError> {
    let expected_len = entry.raw_len as usize;
    match entry.mode {
        StripeMode::CopyIdentical => {
            if !payload.is_empty() {
                return Err(DeltaError::CorruptStripe {
                    stripe_index,
                    message: "copy_identical stripe has non-empty payload".to_string(),
                });
            }
            if base_win.len() != expected_len {
                return Err(DeltaError::CorruptStripe {
                    stripe_index,
                    message: "copy_identical base range mismatch".to_string(),
                });
            }
            Ok(base_win.to_vec())
        }
        StripeMode::DeltaLz4 => {
            if payload.len() < 4 {
                return Err(DeltaError::CorruptStripe {
                    stripe_index,
                    message: "delta_lz4 payload missing ops length".to_string(),
                });
            }
            let ops_len = u32::from_le_bytes(payload[0..4].try_into().expect("ops_len bytes")) as usize;
            let ops = lz4::decompress_block(&payload[4..], ops_len).map_err(|err| DeltaError::CorruptStripe {
                stripe_index,
                message: err.to_string(),
            })?;
            decode_delta_ops(stripe_index, base_win, &ops, expected_len)
        }
        StripeMode::RawLz4 => lz4::decompress_block(payload, expected_len).map_err(|err| DeltaError::CorruptStripe {
            stripe_index,
            message: err.to_string(),
        }),
        StripeMode::RawUncompressed => {
            if payload.len() != expected_len {
                return Err(DeltaError::CorruptStripe {
                    stripe_index,
                    message: format!("raw length {} != expected {expected_len}", payload.len()),
                });
            }
            Ok(payload.to_vec())
        }
    }
}

fn encode_stripe_entry(entry: StripeEntry) -> [u8; STRIPE_ENTRY_BYTES] {
    let mut buf = [0u8; STRIPE_ENTRY_BYTES];
    buf[0] = entry.mode as u8;
    buf[4..8].copy_from_slice(&entry.payload_len.to_le_bytes());
    buf[8..12].copy_from_slice(&entry.raw_len.to_le_bytes());
    buf[12..20].copy_from_slice(&entry.base_offset.to_le_bytes());
    buf
}

fn decode_stripe_entry(bytes: &[u8]) -> Result<StripeEntry, DeltaError> {
    if bytes.len() < STRIPE_ENTRY_BYTES {
        return Err(DeltaError::InvalidHeader("truncated stripe table entry".to_string()));
    }
    if bytes[1..4] != [0u8; 3] {
        return Err(DeltaError::InvalidHeader("non-zero reserved bytes in stripe entry".to_string()));
    }
    let mode = StripeMode::from_u8(bytes[0]).ok_or_else(|| DeltaError::InvalidHeader(format!("unknown stripe mode {}", bytes[0])))?;
    Ok(StripeEntry {
        mode,
        payload_len: u32::from_le_bytes(bytes[4..8].try_into().expect("payload_len")),
        raw_len: u32::from_le_bytes(bytes[8..12].try_into().expect("raw_len")),
        base_offset: u64::from_le_bytes(bytes[12..20].try_into().expect("base_offset")),
    })
}

pub fn encode_bytes(base: &[u8], target: &[u8], opts: DeltaEncodeOptions) -> Result<(Vec<u8>, DeltaStats), DeltaError> {
    validate_options(opts)?;
    let started = Instant::now();
    let base_size = base.len() as u64;
    let target_size = target.len() as u64;
    let stripe_count = if target_size == 0 {
        0u32
    } else {
        let count_u64 = target_size.div_ceil(u64::from(opts.stripe_size));
        if count_u64 > u64::from(MAX_DELTA_STRIPES) {
            return Err(DeltaError::InvalidOptions(format!("stripe count {count_u64} exceeds max")));
        }
        count_u64 as u32
    };
    let base_digest = crate::sha256::digest(base);
    let target_digest = crate::sha256::digest(target);
    let header = DeltaHeader {
        base_digest,
        target_digest,
        base_size,
        target_size,
        stripe_size: opts.stripe_size,
        overlap_bytes: opts.overlap_bytes,
        stripe_count,
        flags: 0,
    };

    let available = std::thread::available_parallelism().map_or(1, usize::from);
    let workers = opts.max_threads.min(available).min((stripe_count as usize).max(1)).max(1);
    let slots: Vec<Mutex<Option<EncodedStripe>>> = (0..stripe_count).map(|_| Mutex::new(None)).collect();
    let next_idx = AtomicUsize::new(0);

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= stripe_count as usize {
                        break;
                    }
                    let s_idx = idx as u32;
                    let t_start = (idx * opts.stripe_size as usize).min(target.len());
                    let t_end = (t_start + opts.stripe_size as usize).min(target.len());
                    let (ref_start, ref_end) = stripe_reference_window(s_idx, opts.stripe_size, opts.overlap_bytes, base_size);
                    let encoded = encode_one_stripe(
                        s_idx,
                        opts.stripe_size,
                        opts.overlap_bytes,
                        base_size,
                        &base[ref_start as usize..ref_end as usize],
                        ref_start,
                        &target[t_start..t_end],
                    );
                    *slots[idx].lock().unwrap_or_else(|p| p.into_inner()) = Some(encoded);
                }
            });
        }
    });

    let stripes: Vec<EncodedStripe> = slots
        .into_iter()
        .map(|slot| slot.into_inner().unwrap_or_else(|p| p.into_inner()).expect("stripe encoded"))
        .collect();
    let identical_stripes = stripes.iter().filter(|s| s.entry.mode == StripeMode::CopyIdentical).count() as u32;
    let payload_total: usize = stripes.iter().map(|s| s.payload.len()).sum();
    let mut out = Vec::with_capacity(DELTA_HEADER_BYTES + stripes.len() * STRIPE_ENTRY_BYTES + payload_total);
    out.extend_from_slice(&encode_header(&header));
    for stripe in &stripes {
        out.extend_from_slice(&encode_stripe_entry(stripe.entry));
    }
    for stripe in &stripes {
        out.extend_from_slice(&stripe.payload);
    }
    let delta_digest = crate::sha256::digest(&out);
    let stats = DeltaStats {
        base_digest,
        target_digest,
        delta_digest,
        base_size,
        target_size,
        delta_size: out.len() as u64,
        stripe_count,
        identical_stripes,
        elapsed_ms: u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX),
    };
    Ok((out, stats))
}

pub fn decode_bytes(base: &[u8], delta: &[u8], opts: DeltaDecodeOptions) -> Result<Vec<u8>, DeltaError> {
    let header = decode_header(delta)?;
    if base.len() as u64 != header.base_size {
        return Err(DeltaError::BaseSizeMismatch {
            expected: header.base_size,
            actual: base.len() as u64,
        });
    }
    let actual_base = crate::sha256::digest(base);
    if actual_base != header.base_digest {
        return Err(DeltaError::BaseDigestMismatch {
            expected: header.base_digest,
            actual: actual_base,
        });
    }
    let stripe_count = header.stripe_count as usize;
    let table_end = DELTA_HEADER_BYTES + stripe_count * STRIPE_ENTRY_BYTES;
    if delta.len() < table_end {
        return Err(DeltaError::InvalidHeader("delta truncated inside stripe table".to_string()));
    }
    let mut entries = Vec::with_capacity(stripe_count);
    let mut offsets = Vec::with_capacity(stripe_count);
    let mut cursor = table_end;
    for idx in 0..stripe_count {
        let entry_start = DELTA_HEADER_BYTES + idx * STRIPE_ENTRY_BYTES;
        let entry = decode_stripe_entry(&delta[entry_start..entry_start + STRIPE_ENTRY_BYTES])?;
        let next = cursor
            .checked_add(entry.payload_len as usize)
            .ok_or_else(|| DeltaError::InvalidHeader("payload offset overflow".to_string()))?;
        if next > delta.len() {
            return Err(DeltaError::CorruptStripe {
                stripe_index: idx as u32,
                message: "payload truncated".to_string(),
            });
        }
        offsets.push((cursor, next));
        entries.push(entry);
        cursor = next;
    }
    if cursor != delta.len() {
        return Err(DeltaError::InvalidHeader("delta has trailing bytes".to_string()));
    }

    let available = std::thread::available_parallelism().map_or(1, usize::from);
    let workers = opts.max_threads.max(1).min(available).min(stripe_count.max(1)).max(1);
    let results: Vec<Mutex<Option<Vec<u8>>>> = (0..stripe_count).map(|_| Mutex::new(None)).collect();
    let next_idx = AtomicUsize::new(0);
    let failed = AtomicBool::new(false);
    let first_err: Mutex<Option<DeltaError>> = Mutex::new(None);

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    if failed.load(Ordering::Relaxed) {
                        break;
                    }
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= stripe_count {
                        break;
                    }
                    let entry = entries[idx];
                    let (p_start, p_end) = offsets[idx];
                    let base_slice = match entry.mode {
                        StripeMode::CopyIdentical => {
                            let start = entry.base_offset as usize;
                            let end = start.saturating_add(entry.raw_len as usize);
                            if end > base.len() {
                                let mut guard = first_err.lock().unwrap_or_else(|p| p.into_inner());
                                if guard.is_none() {
                                    *guard = Some(DeltaError::CorruptStripe {
                                        stripe_index: idx as u32,
                                        message: "copy_identical base offset out of bounds".to_string(),
                                    });
                                }
                                failed.store(true, Ordering::Relaxed);
                                return;
                            }
                            &base[start..end]
                        }
                        StripeMode::DeltaLz4 => {
                            let (ref_start, ref_end) =
                                stripe_reference_window(idx as u32, header.stripe_size, header.overlap_bytes, header.base_size);
                            if entry.base_offset != ref_start {
                                let mut guard = first_err.lock().unwrap_or_else(|p| p.into_inner());
                                if guard.is_none() {
                                    *guard = Some(DeltaError::CorruptStripe {
                                        stripe_index: idx as u32,
                                        message: "delta_lz4 base_offset mismatch".to_string(),
                                    });
                                }
                                failed.store(true, Ordering::Relaxed);
                                return;
                            }
                            &base[ref_start as usize..ref_end as usize]
                        }
                        StripeMode::RawLz4 | StripeMode::RawUncompressed => &[],
                    };
                    match decode_one_stripe(idx as u32, entry, &delta[p_start..p_end], base_slice) {
                        Ok(chunk) => {
                            *results[idx].lock().unwrap_or_else(|p| p.into_inner()) = Some(chunk);
                        }
                        Err(err) => {
                            let mut guard = first_err.lock().unwrap_or_else(|p| p.into_inner());
                            if guard.is_none() {
                                *guard = Some(err);
                            }
                            failed.store(true, Ordering::Relaxed);
                            return;
                        }
                    }
                }
            });
        }
    });

    if let Some(err) = first_err.into_inner().unwrap_or_else(|p| p.into_inner()) {
        return Err(err);
    }
    let mut out = Vec::with_capacity(header.target_size as usize);
    for slot in results {
        let chunk = slot.into_inner().unwrap_or_else(|p| p.into_inner()).expect("stripe decoded");
        out.extend_from_slice(&chunk);
    }
    if out.len() as u64 != header.target_size {
        return Err(DeltaError::TargetSizeMismatch {
            expected: header.target_size,
            actual: out.len() as u64,
        });
    }
    let actual_target = crate::sha256::digest(&out);
    if actual_target != header.target_digest {
        return Err(DeltaError::TargetDigestMismatch {
            expected: header.target_digest,
            actual: actual_target,
        });
    }
    Ok(out)
}

pub fn encode_file(base_path: &Path, target_path: &Path, delta_path: &Path, opts: DeltaEncodeOptions) -> Result<DeltaStats, DeltaError> {
    validate_options(opts)?;
    let started = Instant::now();
    let base_file = File::open(base_path)?;
    let target_file = File::open(target_path)?;
    let base_size = base_file.metadata()?.len();
    let target_size = target_file.metadata()?.len();
    if base_size > MAX_DELTA_TARGET_BYTES || target_size > MAX_DELTA_TARGET_BYTES {
        return Err(DeltaError::InvalidOptions("file exceeds 4 GiB delta limit".to_string()));
    }
    let base_digest = hash_file_parallel_pread(&base_file, base_size, opts.max_threads)?;
    let target_digest = hash_file_parallel_pread(&target_file, target_size, opts.max_threads)?;
    let stripe_count = if target_size == 0 {
        0u32
    } else {
        let count_u64 = target_size.div_ceil(u64::from(opts.stripe_size));
        if count_u64 > u64::from(MAX_DELTA_STRIPES) {
            return Err(DeltaError::InvalidOptions(format!("stripe count {count_u64} exceeds max")));
        }
        count_u64 as u32
    };
    let header = DeltaHeader {
        base_digest,
        target_digest,
        base_size,
        target_size,
        stripe_size: opts.stripe_size,
        overlap_bytes: opts.overlap_bytes,
        stripe_count,
        flags: 0,
    };

    let available = std::thread::available_parallelism().map_or(1, usize::from);
    let workers = opts.max_threads.min(available).min((stripe_count as usize).max(1)).max(1);
    let slots: Vec<Mutex<Option<EncodedStripe>>> = (0..stripe_count).map(|_| Mutex::new(None)).collect();
    let next_idx = AtomicUsize::new(0);
    let failed = AtomicBool::new(false);
    let first_err: Mutex<Option<io::Error>> = Mutex::new(None);

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let mut target_buf = Vec::new();
                let mut base_buf = Vec::new();
                loop {
                    if failed.load(Ordering::Relaxed) {
                        break;
                    }
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= stripe_count as usize {
                        break;
                    }
                    let s_idx = idx as u32;
                    let t_start = u64::from(s_idx) * u64::from(opts.stripe_size);
                    let t_len = (target_size - t_start).min(u64::from(opts.stripe_size)) as usize;
                    target_buf.resize(t_len, 0);
                    if let Err(err) = read_exact_at_portable(&target_file, &mut target_buf, t_start) {
                        let mut guard = first_err.lock().unwrap_or_else(|p| p.into_inner());
                        if guard.is_none() {
                            *guard = Some(err);
                        }
                        failed.store(true, Ordering::Relaxed);
                        return;
                    }
                    let (ref_start, ref_end) = stripe_reference_window(s_idx, opts.stripe_size, opts.overlap_bytes, base_size);
                    let b_len = (ref_end - ref_start) as usize;
                    base_buf.resize(b_len, 0);
                    if b_len > 0
                        && let Err(err) = read_exact_at_portable(&base_file, &mut base_buf, ref_start)
                    {
                        let mut guard = first_err.lock().unwrap_or_else(|p| p.into_inner());
                        if guard.is_none() {
                            *guard = Some(err);
                        }
                        failed.store(true, Ordering::Relaxed);
                        return;
                    }
                    let encoded = encode_one_stripe(
                        s_idx,
                        opts.stripe_size,
                        opts.overlap_bytes,
                        base_size,
                        &base_buf,
                        ref_start,
                        &target_buf,
                    );
                    *slots[idx].lock().unwrap_or_else(|p| p.into_inner()) = Some(encoded);
                }
            });
        }
    });

    if let Some(err) = first_err.into_inner().unwrap_or_else(|p| p.into_inner()) {
        return Err(DeltaError::Io(err));
    }
    let stripes: Vec<EncodedStripe> = slots
        .into_iter()
        .map(|slot| slot.into_inner().unwrap_or_else(|p| p.into_inner()).expect("stripe encoded"))
        .collect();
    let identical_stripes = stripes.iter().filter(|s| s.entry.mode == StripeMode::CopyIdentical).count() as u32;

    let parent = delta_path.parent().unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent)?;
    let tmp_path = parent.join(format!(".delta-enc.{}.tmp", std::process::id()));
    let mut delta_hasher = Sha256::new();
    let mut delta_size = 0u64;
    let write_res = (|| -> io::Result<()> {
        let out_file = OpenOptions::new().write(true).create(true).truncate(true).open(&tmp_path)?;
        let mut writer = BufWriter::new(out_file);
        let head = encode_header(&header);
        writer.write_all(&head)?;
        delta_hasher.update(&head);
        delta_size += head.len() as u64;
        for stripe in &stripes {
            let entry_bytes = encode_stripe_entry(stripe.entry);
            writer.write_all(&entry_bytes)?;
            delta_hasher.update(&entry_bytes);
            delta_size += entry_bytes.len() as u64;
        }
        for stripe in &stripes {
            if !stripe.payload.is_empty() {
                writer.write_all(&stripe.payload)?;
                delta_hasher.update(&stripe.payload);
                delta_size += stripe.payload.len() as u64;
            }
        }
        writer.flush()?;
        drop(writer);
        fs::rename(&tmp_path, delta_path)?;
        Ok(())
    })();
    if let Err(err) = write_res {
        let _ = fs::remove_file(&tmp_path);
        return Err(DeltaError::Io(err));
    }

    Ok(DeltaStats {
        base_digest,
        target_digest,
        delta_digest: delta_hasher.finish(),
        base_size,
        target_size,
        delta_size,
        stripe_count,
        identical_stripes,
        elapsed_ms: u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX),
    })
}

pub fn decode_file(base_path: &Path, delta_path: &Path, output_path: &Path, opts: DeltaDecodeOptions) -> Result<DeltaStats, DeltaError> {
    let started = Instant::now();
    let base_file = File::open(base_path)?;
    let mut delta_file = File::open(delta_path)?;
    let delta_size = delta_file.metadata()?.len();
    let mut head_bytes = [0u8; DELTA_HEADER_BYTES];
    delta_file.read_exact(&mut head_bytes)?;
    let header = decode_header(&head_bytes)?;

    let base_size = base_file.metadata()?.len();
    if base_size != header.base_size {
        return Err(DeltaError::BaseSizeMismatch {
            expected: header.base_size,
            actual: base_size,
        });
    }
    let actual_base = hash_file_parallel_pread(&base_file, base_size, opts.max_threads.max(1))?;
    if actual_base != header.base_digest {
        return Err(DeltaError::BaseDigestMismatch {
            expected: header.base_digest,
            actual: actual_base,
        });
    }
    let delta_digest = hash_file_parallel_pread(&delta_file, delta_size, opts.max_threads.max(1))?;

    let stripe_count = header.stripe_count as usize;
    let table_len = stripe_count * STRIPE_ENTRY_BYTES;
    let mut table_buf = vec![0u8; table_len];
    read_exact_at_portable(&delta_file, &mut table_buf, DELTA_HEADER_BYTES as u64)?;
    let mut entries = Vec::with_capacity(stripe_count);
    let mut payload_offsets = Vec::with_capacity(stripe_count);
    let mut cursor = (DELTA_HEADER_BYTES + table_len) as u64;
    for idx in 0..stripe_count {
        let entry = decode_stripe_entry(&table_buf[idx * STRIPE_ENTRY_BYTES..(idx + 1) * STRIPE_ENTRY_BYTES])?;
        let next = cursor
            .checked_add(u64::from(entry.payload_len))
            .ok_or_else(|| DeltaError::InvalidHeader("delta payload overflow".to_string()))?;
        if next > delta_size {
            return Err(DeltaError::CorruptStripe {
                stripe_index: idx as u32,
                message: "delta payload truncated".to_string(),
            });
        }
        payload_offsets.push(cursor);
        entries.push(entry);
        cursor = next;
    }
    if cursor != delta_size {
        return Err(DeltaError::InvalidHeader("delta file has trailing bytes".to_string()));
    }

    let parent = output_path.parent().unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent)?;
    let tmp_path = parent.join(format!(".delta-dec.{}.tmp", std::process::id()));
    let out_file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(true)
        .open(&tmp_path)?;
    out_file.set_len(header.target_size)?;

    let available = std::thread::available_parallelism().map_or(1, usize::from);
    let workers = opts.max_threads.max(1).min(available).min(stripe_count.max(1)).max(1);
    let next_idx = AtomicUsize::new(0);
    let failed = AtomicBool::new(false);
    let first_err: Mutex<Option<DeltaError>> = Mutex::new(None);

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let mut payload_buf = Vec::new();
                let mut base_buf = Vec::new();
                loop {
                    if failed.load(Ordering::Relaxed) {
                        break;
                    }
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= stripe_count {
                        break;
                    }
                    let entry = entries[idx];
                    let p_len = entry.payload_len as usize;
                    payload_buf.resize(p_len, 0);
                    if p_len > 0
                        && let Err(err) = read_exact_at_portable(&delta_file, &mut payload_buf, payload_offsets[idx])
                    {
                        let mut guard = first_err.lock().unwrap_or_else(|p| p.into_inner());
                        if guard.is_none() {
                            *guard = Some(DeltaError::Io(err));
                        }
                        failed.store(true, Ordering::Relaxed);
                        return;
                    }
                    let base_res: Result<(), DeltaError> = match entry.mode {
                        StripeMode::CopyIdentical => {
                            let end = entry.base_offset.saturating_add(u64::from(entry.raw_len));
                            if end > header.base_size {
                                Err(DeltaError::CorruptStripe {
                                    stripe_index: idx as u32,
                                    message: "copy_identical base range out of bounds".to_string(),
                                })
                            } else {
                                base_buf.resize(entry.raw_len as usize, 0);
                                read_exact_at_portable(&base_file, &mut base_buf, entry.base_offset).map_err(DeltaError::Io)
                            }
                        }
                        StripeMode::DeltaLz4 => {
                            let (ref_start, ref_end) =
                                stripe_reference_window(idx as u32, header.stripe_size, header.overlap_bytes, header.base_size);
                            if entry.base_offset != ref_start {
                                Err(DeltaError::CorruptStripe {
                                    stripe_index: idx as u32,
                                    message: "delta_lz4 base_offset mismatch".to_string(),
                                })
                            } else {
                                let b_len = (ref_end - ref_start) as usize;
                                base_buf.resize(b_len, 0);
                                if b_len > 0 {
                                    read_exact_at_portable(&base_file, &mut base_buf, ref_start).map_err(DeltaError::Io)
                                } else {
                                    Ok(())
                                }
                            }
                        }
                        StripeMode::RawLz4 | StripeMode::RawUncompressed => {
                            base_buf.clear();
                            Ok(())
                        }
                    };
                    if let Err(err) = base_res {
                        let mut guard = first_err.lock().unwrap_or_else(|p| p.into_inner());
                        if guard.is_none() {
                            *guard = Some(err);
                        }
                        failed.store(true, Ordering::Relaxed);
                        return;
                    }
                    match decode_one_stripe(idx as u32, entry, &payload_buf, &base_buf) {
                        Ok(decoded) => {
                            let dst_off = (idx as u64) * u64::from(header.stripe_size);
                            if let Err(err) = write_all_at_portable(&out_file, &decoded, dst_off) {
                                let mut guard = first_err.lock().unwrap_or_else(|p| p.into_inner());
                                if guard.is_none() {
                                    *guard = Some(DeltaError::Io(err));
                                }
                                failed.store(true, Ordering::Relaxed);
                                return;
                            }
                        }
                        Err(err) => {
                            let mut guard = first_err.lock().unwrap_or_else(|p| p.into_inner());
                            if guard.is_none() {
                                *guard = Some(err);
                            }
                            failed.store(true, Ordering::Relaxed);
                            return;
                        }
                    }
                }
            });
        }
    });

    if let Some(err) = first_err.into_inner().unwrap_or_else(|p| p.into_inner()) {
        let _ = fs::remove_file(&tmp_path);
        return Err(err);
    }

    let actual_target = hash_file_parallel_pread(&out_file, header.target_size, opts.max_threads.max(1))?;
    if actual_target != header.target_digest {
        let _ = fs::remove_file(&tmp_path);
        return Err(DeltaError::TargetDigestMismatch {
            expected: header.target_digest,
            actual: actual_target,
        });
    }
    drop(out_file);
    if let Err(err) = fs::rename(&tmp_path, output_path) {
        let _ = fs::remove_file(&tmp_path);
        return Err(DeltaError::Io(err));
    }

    let identical_stripes = entries.iter().filter(|e| e.mode == StripeMode::CopyIdentical).count() as u32;
    Ok(DeltaStats {
        base_digest: header.base_digest,
        target_digest: header.target_digest,
        delta_digest,
        base_size,
        target_size: header.target_size,
        delta_size,
        stripe_count: header.stripe_count,
        identical_stripes,
        elapsed_ms: u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX),
    })
}
