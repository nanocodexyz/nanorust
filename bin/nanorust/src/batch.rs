use crate::remote::Object;
use crate::sha256::{DIGEST_BYTES, Digest};
use nanorust_sim_core::{Canary, armed};

pub const RECORDS_MAGIC: &[u8; 4] = b"nrb1";
pub const WANTS_MAGIC: &[u8; 4] = b"nrw1";
pub const BATCH_RECORDS_MAX: usize = 4096;
pub const BATCH_BYTES_MAX: u64 = 64 * 1024 * 1024;
pub const BATCH_INLINE_BYTES_MAX: u64 = 32 * 1024 * 1024;
pub const OBJECT_HEAD_BYTES_MAX: u64 = 1 + 2 * DIGEST_BYTES as u64;
pub const RECORD_HEAD_BYTES_MAX: u64 = OBJECT_HEAD_BYTES_MAX + 1 + 8;
pub const FRAME_HEAD_BYTES: u64 = 8;
pub const FRAME_BYTES_MAX: u64 = FRAME_HEAD_BYTES + BATCH_BYTES_MAX + BATCH_RECORDS_MAX as u64 * RECORD_HEAD_BYTES_MAX;
pub const LOOKUP_MANIFESTS_MAX: usize = BATCH_RECORDS_MAX / 2;
pub const BATCH_PREFIX: &str = "/v1/batch/";
pub const STATS_PATH: &str = "/v1/stats";

const _: () = assert!(BATCH_INLINE_BYTES_MAX <= BATCH_BYTES_MAX);
const _: () = assert!(BATCH_RECORDS_MAX <= u32::MAX as usize);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    Present(Vec<u8>),
    Missing,
    Deferred,
    Large,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub object: Object,
    pub status: Status,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatchError {
    Magic,
    Truncated,
    Count(u64),
    Kind(u8),
    Status(u8),
    RecordBytes(u64),
    FrameBytes(u64),
    Trailing(u64),
}

impl std::fmt::Display for BatchError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            BatchError::Magic => write!(formatter, "batch has no magic"),
            BatchError::Truncated => write!(formatter, "batch is truncated"),
            BatchError::Count(count) => write!(formatter, "batch of {count} records is over {BATCH_RECORDS_MAX}"),
            BatchError::Kind(tag) => write!(formatter, "batch names object kind {tag}"),
            BatchError::Status(tag) => write!(formatter, "batch names status {tag}"),
            BatchError::RecordBytes(bytes) => write!(formatter, "batch record of {bytes} bytes is over {BATCH_INLINE_BYTES_MAX}"),
            BatchError::FrameBytes(bytes) => write!(formatter, "batch of {bytes} bytes is over its limit"),
            BatchError::Trailing(bytes) => write!(formatter, "batch has {bytes} trailing bytes"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Route {
    Lookup,
    Fetch,
    Missing,
    Upload,
}

impl Route {
    pub const ALL: [Route; 4] = [Route::Lookup, Route::Fetch, Route::Missing, Route::Upload];

    pub fn name(self) -> &'static str {
        match self {
            Route::Lookup => "lookup",
            Route::Fetch => "fetch",
            Route::Missing => "missing",
            Route::Upload => "upload",
        }
    }
}

pub fn route_path(route: Route, key: &Digest) -> String {
    let hex = key.hex();
    format!("{BATCH_PREFIX}{}/{}/{hex}", route.name(), &hex[..2])
}

pub fn parse_route(path: &str) -> Option<(Route, Digest)> {
    let rest = path.strip_prefix(BATCH_PREFIX)?;
    let mut parts = rest.split('/');
    let (Some(name), Some(_), Some(hex), None) = (parts.next(), parts.next(), parts.next(), parts.next()) else {
        return None;
    };
    let route = Route::ALL.into_iter().find(|route| route.name() == name)?;
    let key = Digest::from_hex(hex)?;
    (route_path(route, &key) == path).then_some((route, key))
}

fn kind_tag(object: &Object) -> u8 {
    match object {
        Object::Blob(_) => 0,
        Object::Action(_) => 1,
        Object::Manifests(_) => 2,
        Object::Manifest(_, _) => 3,
        Object::Incremental(_) => 4,
    }
}

fn put_object(out: &mut Vec<u8>, object: &Object) {
    out.push(kind_tag(object));
    match object {
        Object::Blob(key) | Object::Action(key) | Object::Manifests(key) | Object::Incremental(key) => out.extend_from_slice(&key.0),
        Object::Manifest(pre_key, manifest) => {
            out.extend_from_slice(&pre_key.0);
            out.extend_from_slice(&manifest.0);
        }
    }
}

fn status_tag(status: &Status) -> u8 {
    match status {
        Status::Present(_) => 0,
        Status::Missing => 1,
        Status::Deferred if armed(Canary::RemoteBatchDropsStatus) => 1,
        Status::Deferred => 2,
        Status::Large => 3,
    }
}

fn put_count(out: &mut Vec<u8>, magic: &[u8; 4], count: usize) {
    assert!(count <= BATCH_RECORDS_MAX, "a batch holds at most {BATCH_RECORDS_MAX} records");
    out.extend_from_slice(magic);
    out.extend_from_slice(&u32::try_from(count).expect("count fits u32").to_le_bytes());
}

pub fn encode_wants(objects: &[Object]) -> Vec<u8> {
    let mut out = Vec::with_capacity(FRAME_HEAD_BYTES as usize + objects.len() * OBJECT_HEAD_BYTES_MAX as usize);
    put_count(&mut out, WANTS_MAGIC, objects.len());
    for object in objects {
        put_object(&mut out, object);
    }
    out
}

pub fn encode_records(records: &[Record]) -> Vec<u8> {
    let mut out = Vec::new();
    put_count(&mut out, RECORDS_MAGIC, records.len());
    let mut payload = 0u64;
    for record in records {
        put_object(&mut out, &record.object);
        out.push(status_tag(&record.status));
        if let Status::Present(bytes) = &record.status {
            let length = bytes.len() as u64;
            assert!(
                length <= BATCH_INLINE_BYTES_MAX,
                "an inline record is at most {BATCH_INLINE_BYTES_MAX} bytes"
            );
            payload += length;
            out.extend_from_slice(&length.to_le_bytes());
            out.extend_from_slice(bytes);
        }
    }
    assert!(payload <= BATCH_BYTES_MAX, "a batch carries at most {BATCH_BYTES_MAX} bytes");
    out
}

pub fn records_bytes(records: &[Record]) -> u64 {
    records
        .iter()
        .map(|record| match &record.status {
            Status::Present(bytes) => bytes.len() as u64,
            _ => 0,
        })
        .sum()
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, length: u64) -> Result<&'a [u8], BatchError> {
        let left = (self.bytes.len() - self.at) as u64;
        if length > left {
            if armed(Canary::RemoteBatchAcceptsTruncated) {
                let rest = &self.bytes[self.at..];
                self.at = self.bytes.len();
                return Ok(rest);
            }
            return Err(BatchError::Truncated);
        }
        let length = usize::try_from(length).map_err(|_| BatchError::Truncated)?;
        let out = &self.bytes[self.at..self.at + length];
        self.at += length;
        Ok(out)
    }

    fn byte(&mut self) -> Result<u8, BatchError> {
        self.take(1)?.first().copied().ok_or(BatchError::Truncated)
    }

    fn u32(&mut self) -> Result<u32, BatchError> {
        let bytes = self.take(4)?;
        Ok(u32::from_le_bytes(bytes.try_into().map_err(|_| BatchError::Truncated)?))
    }

    fn u64(&mut self) -> Result<u64, BatchError> {
        let bytes = self.take(8)?;
        Ok(u64::from_le_bytes(bytes.try_into().map_err(|_| BatchError::Truncated)?))
    }

    fn digest(&mut self) -> Result<Digest, BatchError> {
        let bytes = self.take(DIGEST_BYTES as u64)?;
        Ok(Digest(bytes.try_into().map_err(|_| BatchError::Truncated)?))
    }

    fn object(&mut self) -> Result<Object, BatchError> {
        let object = match self.byte()? {
            0 => Object::Blob(self.digest()?),
            1 => Object::Action(self.digest()?),
            2 => Object::Manifests(self.digest()?),
            3 => Object::Manifest(self.digest()?, self.digest()?),
            4 => Object::Incremental(self.digest()?),
            tag => return Err(BatchError::Kind(tag)),
        };
        Ok(object)
    }

    fn head(&mut self, magic: &[u8; 4]) -> Result<usize, BatchError> {
        if self.bytes.len() as u64 > FRAME_BYTES_MAX {
            return Err(BatchError::FrameBytes(self.bytes.len() as u64));
        }
        if self.take(4)? != magic {
            return Err(BatchError::Magic);
        }
        let count = self.u32()?;
        if count as usize > BATCH_RECORDS_MAX && !armed(Canary::RemoteBatchIgnoresBounds) {
            return Err(BatchError::Count(u64::from(count)));
        }
        Ok(count as usize)
    }

    fn end(&self) -> Result<(), BatchError> {
        let left = (self.bytes.len() - self.at) as u64;
        if left > 0 && !armed(Canary::RemoteBatchIgnoresTrailing) {
            return Err(BatchError::Trailing(left));
        }
        Ok(())
    }
}

pub fn decode_wants(bytes: &[u8]) -> Result<Vec<Object>, BatchError> {
    let mut reader = Reader { bytes, at: 0 };
    let count = reader.head(WANTS_MAGIC)?;
    let mut out = Vec::with_capacity(count.min(BATCH_RECORDS_MAX));
    for _ in 0..count {
        out.push(reader.object()?);
    }
    reader.end()?;
    Ok(out)
}

pub fn decode_records(bytes: &[u8]) -> Result<Vec<Record>, BatchError> {
    let mut reader = Reader { bytes, at: 0 };
    let count = reader.head(RECORDS_MAGIC)?;
    let mut out = Vec::with_capacity(count.min(BATCH_RECORDS_MAX));
    let mut payload = 0u64;
    for _ in 0..count {
        let object = reader.object()?;
        let status = match reader.byte()? {
            0 => {
                let length = reader.u64()?;
                if length > BATCH_INLINE_BYTES_MAX && !armed(Canary::RemoteBatchIgnoresBounds) {
                    return Err(BatchError::RecordBytes(length));
                }
                payload = payload.saturating_add(length);
                if payload > BATCH_BYTES_MAX && !armed(Canary::RemoteBatchIgnoresBounds) {
                    return Err(BatchError::FrameBytes(payload));
                }
                Status::Present(reader.take(length)?.to_vec())
            }
            1 => Status::Missing,
            2 => Status::Deferred,
            3 => Status::Large,
            tag => return Err(BatchError::Status(tag)),
        };
        out.push(Record { object, status });
    }
    reader.end()?;
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    Inline,
    Missing,
    Deferred,
    Large,
}

pub fn plan(sizes: &[Option<u64>]) -> Vec<Slot> {
    assert!(sizes.len() <= BATCH_RECORDS_MAX);
    let mut total = 0u64;
    sizes
        .iter()
        .map(|size| match *size {
            None => Slot::Missing,
            Some(bytes) if bytes > BATCH_INLINE_BYTES_MAX => Slot::Large,
            Some(bytes) if total + bytes > BATCH_BYTES_MAX && !armed(Canary::RemoteBatchPacksOverBudget) => Slot::Deferred,
            Some(bytes) => {
                total += bytes;
                Slot::Inline
            }
        })
        .collect()
}

pub fn answers(wants: &[Object], records: &[Record]) -> bool {
    wants.len() == records.len() && wants.iter().zip(records).all(|(want, record)| *want == record.object)
}
