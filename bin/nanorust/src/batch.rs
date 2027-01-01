use crate::remote::Object;
use crate::sha256::{DIGEST_BYTES, Digest};
use nanorust_sim_core::{Canary, armed};

pub const RECORDS_MAGIC: &[u8; 4] = b"nrb1";
pub const WANTS_MAGIC: &[u8; 4] = b"nrw1";
pub const BATCH_RECORDS_MAX: usize = 8192;
pub const BATCH_BYTES_MAX: u64 = 64 * 1024 * 1024;
pub const BATCH_INLINE_BYTES_MAX: u64 = 32 * 1024 * 1024;
pub const OBJECT_HEAD_BYTES_MAX: u64 = 1 + 2 * DIGEST_BYTES as u64;
pub const RECORD_HEAD_BYTES_MAX: u64 = OBJECT_HEAD_BYTES_MAX + 1 + 8;
pub const FRAME_HEAD_BYTES: u64 = 8;
pub const FRAME_BYTES_MAX: u64 = FRAME_HEAD_BYTES + BATCH_BYTES_MAX + BATCH_RECORDS_MAX as u64 * RECORD_HEAD_BYTES_MAX;
pub const LOOKUP_MANIFESTS_MAX: usize = BATCH_RECORDS_MAX / 2;
pub const BATCH_PREFIX: &str = "/v1/batch/";
pub const STATS_PATH: &str = "/v1/stats";
pub const STATUS_PATH: &str = "/v1/status";
pub const VERIFY_AND_PIN_PATH: &str = "/v1/verify-and-pin";
pub const PURGE_PATH: &str = "/v1/purge";
pub const SHARD_SELECT_PATH: &str = "/v1/shard/select";
pub const PREPARE_INPUTS_MAX: usize = 4096;
pub const VERIFY_AND_PIN_DIGESTS_MAX: usize = 4096;
pub const SESSION_PIN_TTL_MS_DEFAULT: u64 = 300_000;
pub const SESSION_PIN_TTL_MS_MAX: u64 = 3_600_000;
pub const DEFAULT_NAMESPACE: &str = "default";
pub const NAMESPACE_BYTES_MAX: usize = 64;
pub const SESSION_ID_BYTES_MAX: usize = 128;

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
pub enum BorrowedStatus<'a> {
    Present(&'a [u8]),
    Missing,
    Deferred,
    Large,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BorrowedRecord<'a> {
    pub object: Object,
    pub status: BorrowedStatus<'a>,
}

pub const STATUS_TAG_PRESENT: u8 = 0;
pub const STATUS_TAG_MISSING: u8 = 1;
pub const STATUS_TAG_DEFERRED: u8 = 2;
pub const STATUS_TAG_LARGE: u8 = 3;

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
    Prepare,
}

impl Route {
    pub const ALL: [Route; 5] = [Route::Lookup, Route::Fetch, Route::Missing, Route::Upload, Route::Prepare];

    pub fn name(self) -> &'static str {
        match self {
            Route::Lookup => "lookup",
            Route::Fetch => "fetch",
            Route::Missing => "missing",
            Route::Upload => "upload",
            Route::Prepare => "prepare",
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
    let (Some(name), Some(fan), Some(hex), None) = (parts.next(), parts.next(), parts.next(), parts.next()) else {
        return None;
    };
    if fan.len() != 2 || !crate::remote::is_canonical_hex(hex) || !hex.starts_with(fan) {
        return None;
    }
    let route = Route::ALL.into_iter().find(|route| route.name() == name)?;
    let key = Digest::from_hex(hex)?;
    Some((route, key))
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

pub fn encode_wants_into(objects: &[Object], out: &mut Vec<u8>) {
    out.clear();
    let needed = FRAME_HEAD_BYTES as usize + objects.len() * OBJECT_HEAD_BYTES_MAX as usize;
    if out.capacity() < needed {
        out.reserve(needed - out.capacity());
    }
    put_count(out, WANTS_MAGIC, objects.len());
    for object in objects {
        put_object(out, object);
    }
}

pub fn encode_wants(objects: &[Object]) -> Vec<u8> {
    let mut out = Vec::with_capacity(FRAME_HEAD_BYTES as usize + objects.len() * OBJECT_HEAD_BYTES_MAX as usize);
    encode_wants_into(objects, &mut out);
    out
}

pub fn encode_records_into(records: &[Record], out: &mut Vec<u8>) {
    out.clear();
    let mut payload = 0u64;
    let mut estimated = FRAME_HEAD_BYTES as usize;
    for record in records {
        estimated += RECORD_HEAD_BYTES_MAX as usize;
        if let Status::Present(bytes) = &record.status {
            estimated += bytes.len();
        }
    }
    if out.capacity() < estimated {
        out.reserve(estimated - out.capacity());
    }
    put_count(out, RECORDS_MAGIC, records.len());
    for record in records {
        put_object(out, &record.object);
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
}

pub fn encode_records(records: &[Record]) -> Vec<u8> {
    let mut out = Vec::new();
    encode_records_into(records, &mut out);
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

pub fn write_records_head(out: &mut Vec<u8>, count: usize) {
    out.clear();
    put_count(out, RECORDS_MAGIC, count);
}

pub fn write_record_empty(out: &mut Vec<u8>, object: &Object, slot: Slot) {
    put_object(out, object);
    let tag = match slot {
        Slot::Inline => STATUS_TAG_PRESENT,
        Slot::Missing => STATUS_TAG_MISSING,
        Slot::Deferred if armed(Canary::RemoteBatchDropsStatus) => STATUS_TAG_MISSING,
        Slot::Deferred => STATUS_TAG_DEFERRED,
        Slot::Large => STATUS_TAG_LARGE,
    };
    out.push(tag);
}

pub fn write_record_present(out: &mut Vec<u8>, object: &Object, bytes: &[u8]) {
    let length = bytes.len() as u64;
    assert!(
        length <= BATCH_INLINE_BYTES_MAX,
        "an inline record is at most {BATCH_INLINE_BYTES_MAX} bytes"
    );
    put_object(out, object);
    out.push(STATUS_TAG_PRESENT);
    out.extend_from_slice(&length.to_le_bytes());
    out.extend_from_slice(bytes);
}

pub fn begin_record_present(out: &mut Vec<u8>, object: &Object) -> (usize, usize) {
    put_object(out, object);
    let status_pos = out.len();
    out.push(STATUS_TAG_PRESENT);
    let len_pos = out.len();
    out.extend_from_slice(&0u64.to_le_bytes());
    (status_pos, len_pos)
}

pub fn finish_record_present(out: &mut [u8], len_pos: usize, payload_bytes: u64) {
    assert!(
        payload_bytes <= BATCH_INLINE_BYTES_MAX,
        "an inline record is at most {BATCH_INLINE_BYTES_MAX} bytes"
    );
    out[len_pos..len_pos + 8].copy_from_slice(&payload_bytes.to_le_bytes());
}

pub fn abort_record_as_missing(out: &mut Vec<u8>, status_pos: usize) {
    out.truncate(status_pos + 1);
    out[status_pos] = STATUS_TAG_MISSING;
}

pub fn decode_wants_into(bytes: &[u8], out: &mut Vec<Object>) -> Result<(), BatchError> {
    out.clear();
    let mut reader = Reader { bytes, at: 0 };
    let count = reader.head(WANTS_MAGIC)?;
    let cap = count.min(BATCH_RECORDS_MAX);
    if out.capacity() < cap {
        out.reserve(cap - out.capacity());
    }
    for _ in 0..count {
        out.push(reader.object()?);
    }
    reader.end()?;
    Ok(())
}

pub fn decode_wants(bytes: &[u8]) -> Result<Vec<Object>, BatchError> {
    let mut out = Vec::new();
    decode_wants_into(bytes, &mut out)?;
    Ok(out)
}

pub fn decode_records_borrowed<'a>(bytes: &'a [u8], out: &mut Vec<BorrowedRecord<'a>>) -> Result<(), BatchError> {
    out.clear();
    let mut reader = Reader { bytes, at: 0 };
    let count = reader.head(RECORDS_MAGIC)?;
    let cap = count.min(BATCH_RECORDS_MAX);
    if out.capacity() < cap {
        out.reserve(cap - out.capacity());
    }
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
                BorrowedStatus::Present(reader.take(length)?)
            }
            1 => BorrowedStatus::Missing,
            2 => BorrowedStatus::Deferred,
            3 => BorrowedStatus::Large,
            tag => return Err(BatchError::Status(tag)),
        };
        out.push(BorrowedRecord { object, status });
    }
    reader.end()?;
    Ok(())
}

pub fn decode_records(bytes: &[u8]) -> Result<Vec<Record>, BatchError> {
    let mut borrowed = Vec::new();
    decode_records_borrowed(bytes, &mut borrowed)?;
    Ok(borrowed
        .into_iter()
        .map(|record| Record {
            object: record.object,
            status: match record.status {
                BorrowedStatus::Present(slice) => Status::Present(slice.to_vec()),
                BorrowedStatus::Missing => Status::Missing,
                BorrowedStatus::Deferred => Status::Deferred,
                BorrowedStatus::Large => Status::Large,
            },
        })
        .collect())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    Inline,
    Missing,
    Deferred,
    Large,
}

pub fn plan_into(sizes: &[Option<u64>], out: &mut Vec<Slot>) {
    assert!(sizes.len() <= BATCH_RECORDS_MAX);
    out.clear();
    if out.capacity() < sizes.len() {
        out.reserve(sizes.len() - out.capacity());
    }
    let mut total = 0u64;
    for size in sizes {
        let slot = match *size {
            None => Slot::Missing,
            Some(bytes) if bytes > BATCH_INLINE_BYTES_MAX => Slot::Large,
            Some(bytes) if total + bytes > BATCH_BYTES_MAX && !armed(Canary::RemoteBatchPacksOverBudget) => Slot::Deferred,
            Some(bytes) => {
                total += bytes;
                Slot::Inline
            }
        };
        out.push(slot);
    }
}

pub fn plan(sizes: &[Option<u64>]) -> Vec<Slot> {
    let mut out = Vec::with_capacity(sizes.len());
    plan_into(sizes, &mut out);
    out
}

pub fn answers(wants: &[Object], records: &[Record]) -> bool {
    wants.len() == records.len() && wants.iter().zip(records).all(|(want, record)| *want == record.object)
}

pub fn answers_borrowed(wants: &[Object], records: &[BorrowedRecord<'_>]) -> bool {
    wants.len() == records.len() && wants.iter().zip(records).all(|(want, record)| *want == record.object)
}

pub fn is_valid_namespace(ns: &str) -> bool {
    !ns.is_empty() && ns.len() <= NAMESPACE_BYTES_MAX && ns.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_')
}

pub fn is_valid_session_id(session_id: &str) -> bool {
    !session_id.is_empty()
        && session_id.len() <= SESSION_ID_BYTES_MAX
        && session_id
            .bytes()
            .all(|byte| byte.is_ascii_graphic() && byte != b'"' && byte != b'\\')
}

fn json_escape_into(text: &str, out: &mut String) {
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[usize::from(b >> 4)] as char);
        out.push(HEX[usize::from(b & 0x0f)] as char);
    }
    out
}

fn hex_to_bytes(hex: &str) -> Result<Vec<u8>, String> {
    if !hex.len().is_multiple_of(2) {
        return Err("odd hex length".to_string());
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    for pair in hex.as_bytes().as_chunks::<2>().0 {
        let hi = match pair[0] {
            b'0'..=b'9' => pair[0] - b'0',
            b'a'..=b'f' => pair[0] - b'a' + 10,
            _ => return Err("invalid hex byte".to_string()),
        };
        let lo = match pair[1] {
            b'0'..=b'9' => pair[1] - b'0',
            b'a'..=b'f' => pair[1] - b'a' + 10,
            _ => return Err("invalid hex byte".to_string()),
        };
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn parse_u64_field(value: &crate::json::Value, key: &str) -> Option<u64> {
    match value.get(key) {
        Some(crate::json::Value::Number(num)) => num.parse::<u64>().ok(),
        _ => None,
    }
}

fn parse_bool_field(value: &crate::json::Value, key: &str) -> Option<bool> {
    match value.get(key) {
        Some(crate::json::Value::Bool(flag)) => Some(*flag),
        _ => None,
    }
}

fn parse_digest_list(value: &crate::json::Value, key: &str, max_items: usize) -> Result<Vec<Digest>, String> {
    let Some(field) = value.get(key) else {
        return Ok(Vec::new());
    };
    let crate::json::Value::List(items) = field else {
        return Err(format!("{key} must be an array"));
    };
    if items.len() > max_items {
        return Err(format!("{key} has {} digests, max {max_items}", items.len()));
    }
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        let Some(hex) = item.text() else {
            return Err(format!("{key} entries must be hex strings"));
        };
        if !crate::remote::is_canonical_hex(hex) {
            return Err(format!("invalid digest in {key}: {hex}"));
        }
        let digest = Digest::from_hex(hex).ok_or_else(|| format!("invalid digest in {key}: {hex}"))?;
        out.push(digest);
    }
    Ok(out)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrepareRequest {
    pub session_id: String,
    pub namespace: String,
    pub known_cache_epoch: Option<String>,
    pub action_key: Option<Digest>,
    pub input_blobs: Vec<Digest>,
    pub pin_ttl_ms: u64,
}

impl PrepareRequest {
    pub fn encode_json(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::from("{");
        out.push_str("\"session_id\":");
        json_escape_into(&self.session_id, &mut out);
        out.push_str(",\"namespace\":");
        json_escape_into(&self.namespace, &mut out);
        if let Some(epoch) = &self.known_cache_epoch {
            out.push_str(",\"known_cache_epoch\":");
            json_escape_into(epoch, &mut out);
        }
        if let Some(key) = &self.action_key {
            let _ = write!(out, ",\"action_key\":\"{}\"", key.hex());
        }
        out.push_str(",\"input_blobs\":[");
        for (i, d) in self.input_blobs.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "\"{}\"", d.hex());
        }
        let _ = write!(out, "],\"pin_ttl_ms\":{}}}", self.pin_ttl_ms);
        out
    }

    pub fn decode_json(bytes: &[u8]) -> Result<Self, String> {
        let text = std::str::from_utf8(bytes).map_err(|_| "prepare request is not UTF-8".to_string())?;
        let val = crate::json::parse(text)?;
        let session_id = val
            .get("session_id")
            .and_then(crate::json::Value::text)
            .ok_or_else(|| "missing session_id".to_string())?
            .to_string();
        if !is_valid_session_id(&session_id) {
            return Err("invalid session_id".to_string());
        }
        let namespace = val
            .get("namespace")
            .and_then(crate::json::Value::text)
            .unwrap_or(DEFAULT_NAMESPACE)
            .to_string();
        if !is_valid_namespace(&namespace) {
            return Err("invalid namespace".to_string());
        }
        let known_cache_epoch = val
            .get("known_cache_epoch")
            .and_then(crate::json::Value::text)
            .filter(|s| !s.is_empty())
            .map(str::to_string);
        let action_key = match val.get("action_key") {
            None | Some(crate::json::Value::Null) => None,
            Some(crate::json::Value::Text(hex)) => {
                if !crate::remote::is_canonical_hex(hex) {
                    return Err(format!("invalid action_key: {hex}"));
                }
                Some(Digest::from_hex(hex).ok_or_else(|| "invalid action_key".to_string())?)
            }
            _ => return Err("action_key must be a string".to_string()),
        };
        let input_blobs = parse_digest_list(&val, "input_blobs", PREPARE_INPUTS_MAX)?;
        let pin_ttl_ms = parse_u64_field(&val, "pin_ttl_ms")
            .unwrap_or(SESSION_PIN_TTL_MS_DEFAULT)
            .clamp(1_000, SESSION_PIN_TTL_MS_MAX);
        Ok(Self {
            session_id,
            namespace,
            known_cache_epoch,
            action_key,
            input_blobs,
            pin_ttl_ms,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrepareResponse {
    pub hit: bool,
    pub cache_epoch: String,
    pub epoch_mismatch: bool,
    pub matched_action_key: Option<Digest>,
    pub action_bytes: Option<Vec<u8>>,
    pub manifests: Vec<Digest>,
    pub missing_blobs: Vec<Digest>,
    pub probed_inputs: bool,
    pub pinned_count: usize,
    pub lease_created: bool,
    pub ttl_ms: u64,
}

impl PrepareResponse {
    pub fn encode_json(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::from("{");
        let _ = write!(out, "\"hit\":{},\"cache_epoch\":", self.hit);
        json_escape_into(&self.cache_epoch, &mut out);
        let _ = write!(out, ",\"epoch_mismatch\":{}", self.epoch_mismatch);
        match &self.matched_action_key {
            Some(key) => {
                let _ = write!(out, ",\"matched_action_key\":\"{}\"", key.hex());
            }
            None => out.push_str(",\"matched_action_key\":null"),
        }
        match &self.action_bytes {
            Some(bytes) => {
                let _ = write!(out, ",\"action_hex\":\"{}\"", bytes_to_hex(bytes));
            }
            None => out.push_str(",\"action_hex\":null"),
        }
        out.push_str(",\"manifests\":[");
        for (i, d) in self.manifests.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "\"{}\"", d.hex());
        }
        out.push_str("],\"missing_blobs\":[");
        for (i, d) in self.missing_blobs.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "\"{}\"", d.hex());
        }
        let _ = write!(
            out,
            "],\"probed_inputs\":{},\"pinned_count\":{},\"lease_created\":{},\"ttl_ms\":{}}}",
            self.probed_inputs, self.pinned_count, self.lease_created, self.ttl_ms
        );
        out
    }

    pub fn decode_json(bytes: &[u8]) -> Result<Self, String> {
        let text = std::str::from_utf8(bytes).map_err(|_| "prepare response is not UTF-8".to_string())?;
        let val = crate::json::parse(text)?;
        let hit = parse_bool_field(&val, "hit").ok_or_else(|| "missing hit".to_string())?;
        let cache_epoch = val
            .get("cache_epoch")
            .and_then(crate::json::Value::text)
            .ok_or_else(|| "missing cache_epoch".to_string())?
            .to_string();
        let epoch_mismatch = parse_bool_field(&val, "epoch_mismatch").unwrap_or(false);
        let matched_action_key = val
            .get("matched_action_key")
            .and_then(crate::json::Value::text)
            .and_then(Digest::from_hex);
        let action_bytes = match val.get("action_hex").and_then(crate::json::Value::text) {
            Some(hex) => Some(hex_to_bytes(hex)?),
            None => None,
        };
        let manifests = parse_digest_list(&val, "manifests", LOOKUP_MANIFESTS_MAX)?;
        let missing_blobs = parse_digest_list(&val, "missing_blobs", PREPARE_INPUTS_MAX)?;
        let probed_inputs = parse_bool_field(&val, "probed_inputs").unwrap_or(false);
        let pinned_count = parse_u64_field(&val, "pinned_count").unwrap_or(0) as usize;
        let lease_created = parse_bool_field(&val, "lease_created").unwrap_or(false);
        let ttl_ms = parse_u64_field(&val, "ttl_ms").unwrap_or(0);
        Ok(Self {
            hit,
            cache_epoch,
            epoch_mismatch,
            matched_action_key,
            action_bytes,
            manifests,
            missing_blobs,
            probed_inputs,
            pinned_count,
            lease_created,
            ttl_ms,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyAndPinRequest {
    pub session_id: String,
    pub namespace: String,
    pub known_cache_epoch: Option<String>,
    pub digests: Vec<Digest>,
    pub pin_ttl_ms: u64,
}

impl VerifyAndPinRequest {
    pub fn encode_json(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::from("{");
        out.push_str("\"session_id\":");
        json_escape_into(&self.session_id, &mut out);
        out.push_str(",\"namespace\":");
        json_escape_into(&self.namespace, &mut out);
        if let Some(epoch) = &self.known_cache_epoch {
            out.push_str(",\"known_cache_epoch\":");
            json_escape_into(epoch, &mut out);
        }
        out.push_str(",\"digests\":[");
        for (i, d) in self.digests.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "\"{}\"", d.hex());
        }
        let _ = write!(out, "],\"pin_ttl_ms\":{}}}", self.pin_ttl_ms);
        out
    }

    pub fn decode_json(bytes: &[u8]) -> Result<Self, String> {
        let text = std::str::from_utf8(bytes).map_err(|_| "verify-and-pin request is not UTF-8".to_string())?;
        let val = crate::json::parse(text)?;
        let session_id = val
            .get("session_id")
            .and_then(crate::json::Value::text)
            .ok_or_else(|| "missing session_id".to_string())?
            .to_string();
        if !is_valid_session_id(&session_id) {
            return Err("invalid session_id".to_string());
        }
        let namespace = val
            .get("namespace")
            .and_then(crate::json::Value::text)
            .unwrap_or(DEFAULT_NAMESPACE)
            .to_string();
        if !is_valid_namespace(&namespace) {
            return Err("invalid namespace".to_string());
        }
        let known_cache_epoch = val
            .get("known_cache_epoch")
            .and_then(crate::json::Value::text)
            .filter(|s| !s.is_empty())
            .map(str::to_string);
        let digests = parse_digest_list(&val, "digests", VERIFY_AND_PIN_DIGESTS_MAX)?;
        let pin_ttl_ms = parse_u64_field(&val, "pin_ttl_ms")
            .unwrap_or(SESSION_PIN_TTL_MS_DEFAULT)
            .clamp(1_000, SESSION_PIN_TTL_MS_MAX);
        Ok(Self {
            session_id,
            namespace,
            known_cache_epoch,
            digests,
            pin_ttl_ms,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyAndPinResponse {
    pub cache_epoch: String,
    pub epoch_mismatch: bool,
    pub lease_created: bool,
    pub ttl_ms: u64,
    pub pinned_count: usize,
    pub missing_digests: Vec<Digest>,
    pub unpinned_digests: Vec<Digest>,
}

impl VerifyAndPinResponse {
    pub fn encode_json(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::from("{\"cache_epoch\":");
        json_escape_into(&self.cache_epoch, &mut out);
        let _ = write!(
            out,
            ",\"epoch_mismatch\":{},\"lease_created\":{},\"ttl_ms\":{},\"pinned_count\":{},\"missing_digests\":[",
            self.epoch_mismatch, self.lease_created, self.ttl_ms, self.pinned_count
        );
        for (i, d) in self.missing_digests.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "\"{}\"", d.hex());
        }
        out.push_str("],\"unpinned_digests\":[");
        for (i, d) in self.unpinned_digests.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "\"{}\"", d.hex());
        }
        out.push_str("]}");
        out
    }

    pub fn decode_json(bytes: &[u8]) -> Result<Self, String> {
        let text = std::str::from_utf8(bytes).map_err(|_| "verify-and-pin response is not UTF-8".to_string())?;
        let val = crate::json::parse(text)?;
        let cache_epoch = val
            .get("cache_epoch")
            .and_then(crate::json::Value::text)
            .ok_or_else(|| "missing cache_epoch".to_string())?
            .to_string();
        let epoch_mismatch = parse_bool_field(&val, "epoch_mismatch").unwrap_or(false);
        let lease_created = parse_bool_field(&val, "lease_created").unwrap_or(false);
        let ttl_ms = parse_u64_field(&val, "ttl_ms").unwrap_or(0);
        let pinned_count = parse_u64_field(&val, "pinned_count").unwrap_or(0) as usize;
        let missing_digests = parse_digest_list(&val, "missing_digests", VERIFY_AND_PIN_DIGESTS_MAX)?;
        let unpinned_digests = parse_digest_list(&val, "unpinned_digests", VERIFY_AND_PIN_DIGESTS_MAX)?;
        Ok(Self {
            cache_epoch,
            epoch_mismatch,
            lease_created,
            ttl_ms,
            pinned_count,
            missing_digests,
            unpinned_digests,
        })
    }
}
