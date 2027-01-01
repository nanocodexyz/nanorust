use crate::meet::{
    Answer, Ask, MEET_HOLD_MILLISECONDS_MAX, MEET_POLL_MILLISECONDS_MAX, MEET_POLL_MILLISECONDS_MIN, MEET_TTL_MILLISECONDS_MAX,
    MEET_TTL_MILLISECONDS_MIN, Verb,
};
use crate::remote::Object;
use crate::sha256::Digest;
pub const LOOKUP_FRESH_MS: u64 = 15_000;
use nanorust_sim_core::{Canary, armed};
use std::sync::Arc;

pub const SHARD_COUNT: usize = 64;
pub const SHARD_MASK: usize = SHARD_COUNT - 1;
pub const MANIFEST_RING_PER_KEY_MAX: usize = 64;
pub const INDEX_SLOTS_PER_SHARD_MAX: usize = 4096;
pub const INDEX_SLOTS_PER_SHARD_DEFAULT: usize = 512;
pub const OBJECT_SLOTS_PER_SHARD_MAX: usize = 16_384;
pub const OBJECT_SLOTS_PER_SHARD_DEFAULT: usize = 4096;
pub const FLIGHT_SLOTS_PER_SHARD_MAX: usize = 1024;
pub const FLIGHT_SLOTS_PER_SHARD_DEFAULT: usize = 256;
pub const LEASE_SLOTS_PER_SHARD_MAX: usize = 1024;
pub const LEASE_SLOTS_PER_SHARD_DEFAULT: usize = 1024;
pub const FRESH_SLOTS_PER_SHARD_MAX: usize = 1024;
pub const FRESH_SLOTS_PER_SHARD_DEFAULT: usize = 1024;
pub const HOT_CACHE_SLOTS_PER_SHARD_MAX: usize = 4096;
pub const HOT_CACHE_SLOTS_PER_SHARD_DEFAULT: usize = 512;
pub const HOT_CACHE_ENTRY_BYTES_MAX: usize = 4 * 1024 * 1024;
pub const HOT_CACHE_BYTES_DEFAULT: u64 = 256 * 1024 * 1024;
pub const SLAB_BYTES_MAX: usize = 4 * 1024 * 1024;
pub const CACHE_EPOCH_NAMESPACES_MAX: usize = 256;
pub const CACHE_EPOCH_NAMESPACES_DEFAULT: usize = 64;
pub const SESSION_PIN_SESSIONS_MAX: usize = 4096;
pub const SESSION_PIN_SESSIONS_DEFAULT: usize = 1024;
pub const SESSION_PIN_DIGESTS_PER_SESSION_MAX: usize = 8192;

const NONE_IDX: u32 = u32::MAX;
const ZERO_DIGEST: Digest = Digest([0u8; 32]);

const _: () = assert!(SHARD_COUNT.is_power_of_two());
const _: () = assert!(MANIFEST_RING_PER_KEY_MAX >= 1);
const _: () = assert!(INDEX_SLOTS_PER_SHARD_DEFAULT <= INDEX_SLOTS_PER_SHARD_MAX);
const _: () = assert!(OBJECT_SLOTS_PER_SHARD_DEFAULT <= OBJECT_SLOTS_PER_SHARD_MAX);
const _: () = assert!(FLIGHT_SLOTS_PER_SHARD_DEFAULT <= FLIGHT_SLOTS_PER_SHARD_MAX);
const _: () = assert!(LEASE_SLOTS_PER_SHARD_DEFAULT <= LEASE_SLOTS_PER_SHARD_MAX);
const _: () = assert!(FRESH_SLOTS_PER_SHARD_DEFAULT <= FRESH_SLOTS_PER_SHARD_MAX);
const _: () = assert!(HOT_CACHE_SLOTS_PER_SHARD_DEFAULT <= HOT_CACHE_SLOTS_PER_SHARD_MAX);
const _: () = assert!(HOT_CACHE_ENTRY_BYTES_MAX as u64 <= HOT_CACHE_BYTES_DEFAULT);

fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

fn digest_u64(digest: &Digest, offset: usize) -> u64 {
    u64::from_le_bytes([
        digest.0[offset],
        digest.0[offset + 1],
        digest.0[offset + 2],
        digest.0[offset + 3],
        digest.0[offset + 4],
        digest.0[offset + 5],
        digest.0[offset + 6],
        digest.0[offset + 7],
    ])
}

pub fn shard_of_digest(digest: &Digest) -> usize {
    usize::from(digest.0[0]) & SHARD_MASK
}

pub fn shard_of_object(object: &Object) -> usize {
    match object {
        Object::Blob(digest)
        | Object::Action(digest)
        | Object::Manifests(digest)
        | Object::Incremental(digest)
        | Object::Manifest(digest, _) => shard_of_digest(digest),
    }
}

fn digest_table_hash(digest: &Digest) -> usize {
    mix64(digest_u64(digest, 8)) as usize
}

fn table_cap_for(max_entries: usize) -> usize {
    let doubled = max_entries.saturating_mul(2).max(4);
    doubled.next_power_of_two()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ObjectKind {
    Blob = 0,
    Action = 1,
    Manifest = 2,
    Incremental = 3,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObjectKey {
    pub kind: ObjectKind,
    pub primary: Digest,
    pub secondary: Digest,
}

impl ObjectKey {
    pub fn from_object(object: &Object) -> Option<ObjectKey> {
        match object {
            Object::Blob(digest) => Some(ObjectKey {
                kind: ObjectKind::Blob,
                primary: *digest,
                secondary: ZERO_DIGEST,
            }),
            Object::Action(key) => Some(ObjectKey {
                kind: ObjectKind::Action,
                primary: *key,
                secondary: ZERO_DIGEST,
            }),
            Object::Manifest(pre_key, manifest) => Some(ObjectKey {
                kind: ObjectKind::Manifest,
                primary: *pre_key,
                secondary: *manifest,
            }),
            Object::Incremental(lineage) => Some(ObjectKey {
                kind: ObjectKind::Incremental,
                primary: *lineage,
                secondary: ZERO_DIGEST,
            }),
            Object::Manifests(_) => None,
        }
    }

    pub fn to_object(self) -> Object {
        match self.kind {
            ObjectKind::Blob => Object::Blob(self.primary),
            ObjectKind::Action => Object::Action(self.primary),
            ObjectKind::Manifest => Object::Manifest(self.primary, self.secondary),
            ObjectKind::Incremental => Object::Incremental(self.primary),
        }
    }

    pub fn shard(self) -> usize {
        shard_of_digest(&self.primary)
    }

    fn table_hash(self) -> usize {
        let a = digest_u64(&self.primary, 8);
        let b = digest_u64(&self.secondary, 0).rotate_left(13);
        mix64(a ^ b ^ (u64::from(self.kind as u8) << 56)) as usize
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum FlightKind {
    Blob = 0,
    Action = 1,
    Manifests = 2,
    Manifest = 3,
    Incremental = 4,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FlightKey {
    pub kind: FlightKind,
    pub primary: Digest,
    pub secondary: Digest,
}

impl FlightKey {
    pub fn from_object(object: &Object) -> FlightKey {
        match object {
            Object::Blob(digest) => FlightKey {
                kind: FlightKind::Blob,
                primary: *digest,
                secondary: ZERO_DIGEST,
            },
            Object::Action(key) => FlightKey {
                kind: FlightKind::Action,
                primary: *key,
                secondary: ZERO_DIGEST,
            },
            Object::Manifests(pre_key) => FlightKey {
                kind: FlightKind::Manifests,
                primary: *pre_key,
                secondary: ZERO_DIGEST,
            },
            Object::Manifest(pre_key, manifest) => FlightKey {
                kind: FlightKind::Manifest,
                primary: *pre_key,
                secondary: *manifest,
            },
            Object::Incremental(lineage) => FlightKey {
                kind: FlightKind::Incremental,
                primary: *lineage,
                secondary: ZERO_DIGEST,
            },
        }
    }

    pub fn shard(self) -> usize {
        shard_of_digest(&self.primary)
    }

    fn table_hash(self) -> usize {
        let a = digest_u64(&self.primary, 8);
        let b = digest_u64(&self.secondary, 0).rotate_left(17);
        mix64(a ^ b ^ (u64::from(self.kind as u8) << 56)) as usize
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ManifestEntry {
    pub mtime_ns: u64,
    pub digest: Digest,
}

const EMPTY_MANIFEST_ENTRY: ManifestEntry = ManifestEntry {
    mtime_ns: 0,
    digest: ZERO_DIGEST,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Full,
    ObjectTooLarge { bytes: u64, max_bytes: u64 },
    FlightsFull,
    ManifestIndexFull,
    InvalidObject,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Refusal::Full => write!(formatter, "cas store is full"),
            Refusal::ObjectTooLarge { bytes, max_bytes } => {
                write!(formatter, "object of {bytes} bytes exceeds store limit {max_bytes}")
            }
            Refusal::FlightsFull => write!(formatter, "inflight coalescing table is full"),
            Refusal::ManifestIndexFull => write!(formatter, "manifest index is full"),
            Refusal::InvalidObject => write!(formatter, "invalid object kind for operation"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvictedObject {
    pub key: ObjectKey,
    pub bytes: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PutOutcome {
    Inserted,
    Existing { previous_bytes: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlightStep {
    Local,
    Fetch,
    Wait,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CasConfig {
    pub max_bytes: u64,
    pub hot_cache_bytes_max: u64,
    pub manifest_slots_per_shard_max: usize,
    pub object_slots_per_shard_max: usize,
    pub hot_cache_slots_per_shard_max: usize,
    pub flight_slots_per_shard_max: usize,
    pub lease_slots_per_shard_max: usize,
    pub fresh_slots_per_shard_max: usize,
}

impl Default for CasConfig {
    fn default() -> Self {
        CasConfig {
            max_bytes: u64::MAX,
            hot_cache_bytes_max: HOT_CACHE_BYTES_DEFAULT,
            manifest_slots_per_shard_max: INDEX_SLOTS_PER_SHARD_DEFAULT,
            object_slots_per_shard_max: OBJECT_SLOTS_PER_SHARD_DEFAULT,
            hot_cache_slots_per_shard_max: HOT_CACHE_SLOTS_PER_SHARD_DEFAULT,
            flight_slots_per_shard_max: FLIGHT_SLOTS_PER_SHARD_DEFAULT,
            lease_slots_per_shard_max: LEASE_SLOTS_PER_SHARD_DEFAULT,
            fresh_slots_per_shard_max: FRESH_SLOTS_PER_SHARD_DEFAULT,
        }
    }
}

impl CasConfig {
    pub fn validate(&self) {
        assert!(self.manifest_slots_per_shard_max <= INDEX_SLOTS_PER_SHARD_MAX);
        assert!(self.object_slots_per_shard_max <= OBJECT_SLOTS_PER_SHARD_MAX);
        assert!(self.hot_cache_slots_per_shard_max <= HOT_CACHE_SLOTS_PER_SHARD_MAX);
        assert!(self.flight_slots_per_shard_max <= FLIGHT_SLOTS_PER_SHARD_MAX);
        assert!(self.lease_slots_per_shard_max <= LEASE_SLOTS_PER_SHARD_MAX);
        assert!(self.fresh_slots_per_shard_max <= FRESH_SLOTS_PER_SHARD_MAX);
    }

    pub fn cache_epoch_namespaces_max(&self) -> usize {
        CACHE_EPOCH_NAMESPACES_DEFAULT
    }

    pub fn session_pin_sessions_max(&self) -> usize {
        SESSION_PIN_SESSIONS_DEFAULT
    }
}

struct ManifestSlot {
    pre_key: Digest,
    entries: [ManifestEntry; MANIFEST_RING_PER_KEY_MAX],
    len: u16,
    seeded: bool,
    occupied: bool,
    prev: u32,
    next: u32,
}

impl ManifestSlot {
    fn empty() -> Self {
        ManifestSlot {
            pre_key: ZERO_DIGEST,
            entries: [EMPTY_MANIFEST_ENTRY; MANIFEST_RING_PER_KEY_MAX],
            len: 0,
            seeded: false,
            occupied: false,
            prev: NONE_IDX,
            next: NONE_IDX,
        }
    }

    fn insert_entry(&mut self, entry: ManifestEntry) {
        let count = usize::from(self.len);
        for index in 0..count {
            if self.entries[index].digest == entry.digest {
                if entry.mtime_ns > self.entries[index].mtime_ns {
                    self.entries[index].mtime_ns = entry.mtime_ns;
                    self.sort_newest_first();
                }
                return;
            }
        }
        if count < MANIFEST_RING_PER_KEY_MAX {
            self.entries[count] = entry;
            self.len += 1;
            self.sort_newest_first();
            return;
        }
        let last = self.entries[MANIFEST_RING_PER_KEY_MAX - 1];
        if (entry.mtime_ns, entry.digest) > (last.mtime_ns, last.digest) {
            self.entries[MANIFEST_RING_PER_KEY_MAX - 1] = entry;
            self.sort_newest_first();
        }
    }

    fn remove_digest(&mut self, target: &Digest) -> bool {
        let count = usize::from(self.len);
        for index in 0..count {
            if self.entries[index].digest == *target {
                for shift in index + 1..count {
                    self.entries[shift - 1] = self.entries[shift];
                }
                self.entries[count - 1] = EMPTY_MANIFEST_ENTRY;
                self.len -= 1;
                return true;
            }
        }
        false
    }

    fn sort_newest_first(&mut self) {
        let count = usize::from(self.len);
        let slice = &mut self.entries[..count];
        let mut i = 1usize;
        while i < slice.len() {
            let mut j = i;
            while j > 0 && (slice[j].mtime_ns, slice[j].digest) > (slice[j - 1].mtime_ns, slice[j - 1].digest) {
                slice.swap(j, j - 1);
                j -= 1;
            }
            i += 1;
        }
    }
}

pub struct ManifestShard {
    table: Vec<u32>,
    mask: usize,
    slots: Vec<ManifestSlot>,
    slots_max: usize,
    len: usize,
    head: u32,
    tail: u32,
    free_head: u32,
}

impl ManifestShard {
    pub fn new(slots_max: usize) -> Self {
        assert!(slots_max <= INDEX_SLOTS_PER_SHARD_MAX);
        let cap = table_cap_for(slots_max);
        ManifestShard {
            table: vec![NONE_IDX; cap],
            mask: cap - 1,
            slots: Vec::new(),
            slots_max,
            len: 0,
            head: NONE_IDX,
            tail: NONE_IDX,
            free_head: NONE_IDX,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn find_table_pos(&self, pre_key: &Digest) -> Option<(usize, u32)> {
        let mut pos = digest_table_hash(pre_key) & self.mask;
        for _ in 0..=self.mask {
            let idx = self.table[pos];
            if idx == NONE_IDX {
                return None;
            }
            if self.slots[idx as usize].pre_key == *pre_key {
                return Some((pos, idx));
            }
            pos = (pos + 1) & self.mask;
        }
        None
    }

    fn table_insert(&mut self, pre_key: &Digest, slot_idx: u32) {
        let mut pos = digest_table_hash(pre_key) & self.mask;
        for _ in 0..=self.mask {
            if self.table[pos] == NONE_IDX {
                self.table[pos] = slot_idx;
                return;
            }
            pos = (pos + 1) & self.mask;
        }
        unreachable!("open-addressed manifest table exceeded load factor");
    }

    fn table_remove_at(&mut self, pos: usize) {
        let mut hole = pos;
        let mut cur = (hole + 1) & self.mask;
        while self.table[cur] != NONE_IDX {
            let idx = self.table[cur] as usize;
            let home = digest_table_hash(&self.slots[idx].pre_key) & self.mask;
            let dist_cur = cur.wrapping_sub(home) & self.mask;
            let dist_hole = cur.wrapping_sub(hole) & self.mask;
            if dist_cur >= dist_hole {
                self.table[hole] = self.table[cur];
                hole = cur;
            }
            cur = (cur + 1) & self.mask;
        }
        self.table[hole] = NONE_IDX;
    }

    fn unlink_lru(&mut self, idx: u32) {
        let prev = self.slots[idx as usize].prev;
        let next = self.slots[idx as usize].next;
        if prev == NONE_IDX {
            self.head = next;
        } else {
            self.slots[prev as usize].next = next;
        }
        if next == NONE_IDX {
            self.tail = prev;
        } else {
            self.slots[next as usize].prev = prev;
        }
        self.slots[idx as usize].prev = NONE_IDX;
        self.slots[idx as usize].next = NONE_IDX;
    }

    fn push_front_lru(&mut self, idx: u32) {
        let old_head = self.head;
        self.slots[idx as usize].prev = NONE_IDX;
        self.slots[idx as usize].next = old_head;
        if old_head == NONE_IDX {
            self.tail = idx;
        } else {
            self.slots[old_head as usize].prev = idx;
        }
        self.head = idx;
    }

    fn alloc_slot(&mut self, pre_key: Digest) -> Result<u32, Refusal> {
        if self.slots_max == 0 {
            return Err(Refusal::ManifestIndexFull);
        }
        if self.len >= self.slots_max {
            let victim = self.tail;
            assert!(victim != NONE_IDX);
            let victim_key = self.slots[victim as usize].pre_key;
            let (table_pos, found_idx) = self.find_table_pos(&victim_key).expect("lru tail in table");
            assert_eq!(found_idx, victim);
            self.table_remove_at(table_pos);
            self.unlink_lru(victim);
            self.slots[victim as usize] = ManifestSlot::empty();
            self.slots[victim as usize].pre_key = pre_key;
            self.slots[victim as usize].occupied = true;
            self.table_insert(&pre_key, victim);
            self.push_front_lru(victim);
            return Ok(victim);
        }
        let idx = if self.free_head != NONE_IDX {
            let recycled = self.free_head;
            self.free_head = self.slots[recycled as usize].next;
            self.slots[recycled as usize] = ManifestSlot::empty();
            recycled
        } else {
            let next_idx = u32::try_from(self.slots.len()).expect("slot index fits u32");
            self.slots.push(ManifestSlot::empty());
            next_idx
        };
        self.slots[idx as usize].pre_key = pre_key;
        self.slots[idx as usize].occupied = true;
        self.table_insert(&pre_key, idx);
        self.push_front_lru(idx);
        self.len += 1;
        Ok(idx)
    }

    pub fn lookup_into(&self, pre_key: &Digest, out: &mut [Digest]) -> Option<(usize, bool)> {
        let (_, idx) = self.find_table_pos(pre_key)?;
        let slot = &self.slots[idx as usize];
        let count = usize::from(slot.len).min(out.len());
        for index in 0..count {
            out[index] = slot.entries[index].digest;
        }
        Some((count, slot.seeded))
    }

    pub fn lookup_is_head_into(&self, pre_key: &Digest, out: &mut [Digest]) -> Option<(usize, bool, bool)> {
        let (_, idx) = self.find_table_pos(pre_key)?;
        let slot = &self.slots[idx as usize];
        let count = usize::from(slot.len).min(out.len());
        for index in 0..count {
            out[index] = slot.entries[index].digest;
        }
        Some((count, slot.seeded, idx == self.head))
    }

    pub fn touch_only(&mut self, pre_key: &Digest) {
        if let Some((_, idx)) = self.find_table_pos(pre_key)
            && idx != self.head
        {
            self.unlink_lru(idx);
            self.push_front_lru(idx);
        }
    }

    pub fn lookup_touch_into(&mut self, pre_key: &Digest, out: &mut [Digest]) -> Option<(usize, bool)> {
        let (_, idx) = self.find_table_pos(pre_key)?;
        if idx != self.head {
            self.unlink_lru(idx);
            self.push_front_lru(idx);
        }
        let slot = &self.slots[idx as usize];
        let count = usize::from(slot.len).min(out.len());
        for index in 0..count {
            out[index] = slot.entries[index].digest;
        }
        Some((count, slot.seeded))
    }

    pub fn record_manifest(&mut self, pre_key: Digest, mtime_ns: u64, manifest: Digest, mark_seeded: bool) -> Result<(), Refusal> {
        let idx = match self.find_table_pos(&pre_key) {
            Some((_, idx)) => {
                self.unlink_lru(idx);
                self.push_front_lru(idx);
                idx
            }
            None => self.alloc_slot(pre_key)?,
        };
        let slot = &mut self.slots[idx as usize];
        slot.insert_entry(ManifestEntry {
            mtime_ns,
            digest: manifest,
        });
        if mark_seeded {
            slot.seeded = true;
        }
        Ok(())
    }

    pub fn seed(&mut self, pre_key: Digest, entries: &[ManifestEntry]) -> Result<(), Refusal> {
        let idx = match self.find_table_pos(&pre_key) {
            Some((_, idx)) => {
                self.unlink_lru(idx);
                self.push_front_lru(idx);
                idx
            }
            None => self.alloc_slot(pre_key)?,
        };
        let slot = &mut self.slots[idx as usize];
        for entry in entries {
            slot.insert_entry(*entry);
        }
        slot.seeded = true;
        Ok(())
    }

    pub fn remove_manifest(&mut self, pre_key: &Digest, manifest: &Digest) -> bool {
        let Some((_, idx)) = self.find_table_pos(pre_key) else {
            return false;
        };
        self.slots[idx as usize].remove_digest(manifest)
    }

    pub fn check(&self) {
        assert!(self.len <= self.slots_max);
        assert!(self.table.len().is_power_of_two());
        assert_eq!(self.mask, self.table.len() - 1);
        let mut table_count = 0usize;
        for (pos, &idx) in self.table.iter().enumerate() {
            if idx == NONE_IDX {
                continue;
            }
            table_count += 1;
            let slot = &self.slots[idx as usize];
            assert!(slot.occupied);
            let (found_pos, found_idx) = self.find_table_pos(&slot.pre_key).expect("manifest entry reachable");
            assert_eq!(found_pos, pos);
            assert_eq!(found_idx, idx);
            let count = usize::from(slot.len);
            assert!(count <= MANIFEST_RING_PER_KEY_MAX);
            for i in 1..count {
                let prev = (slot.entries[i - 1].mtime_ns, slot.entries[i - 1].digest);
                let curr = (slot.entries[i].mtime_ns, slot.entries[i].digest);
                assert!(prev > curr);
            }
            for i in 0..count {
                for j in i + 1..count {
                    assert_ne!(slot.entries[i].digest, slot.entries[j].digest);
                }
            }
        }
        assert_eq!(table_count, self.len);
        let mut lru_count = 0usize;
        let mut cur = self.head;
        let mut prev = NONE_IDX;
        while cur != NONE_IDX {
            let slot = &self.slots[cur as usize];
            assert!(slot.occupied);
            assert_eq!(slot.prev, prev);
            prev = cur;
            cur = slot.next;
            lru_count += 1;
            assert!(lru_count <= self.len);
        }
        assert_eq!(prev, self.tail);
        assert_eq!(lru_count, self.len);
    }
}

struct ObjectNode {
    key: ObjectKey,
    bytes: u64,
    pin_count: u32,
    prev: u32,
    next: u32,
    occupied: bool,
}

impl ObjectNode {
    fn empty() -> Self {
        ObjectNode {
            key: ObjectKey {
                kind: ObjectKind::Blob,
                primary: ZERO_DIGEST,
                secondary: ZERO_DIGEST,
            },
            bytes: 0,
            pin_count: 0,
            prev: NONE_IDX,
            next: NONE_IDX,
            occupied: false,
        }
    }
}

pub struct ObjectShard {
    table: Vec<u32>,
    mask: usize,
    nodes: Vec<ObjectNode>,
    entries_max: usize,
    max_bytes: u64,
    entries: u64,
    bytes: u64,
    head: u32,
    tail: u32,
    free_head: u32,
}

impl ObjectShard {
    pub fn new(entries_max: usize, max_bytes: u64) -> Self {
        assert!(entries_max <= OBJECT_SLOTS_PER_SHARD_MAX);
        let cap = table_cap_for(entries_max);
        ObjectShard {
            table: vec![NONE_IDX; cap],
            mask: cap - 1,
            nodes: Vec::new(),
            entries_max,
            max_bytes,
            entries: 0,
            bytes: 0,
            head: NONE_IDX,
            tail: NONE_IDX,
            free_head: NONE_IDX,
        }
    }

    pub fn entries(&self) -> u64 {
        self.entries
    }

    pub fn bytes(&self) -> u64 {
        self.bytes
    }

    pub fn max_bytes(&self) -> u64 {
        self.max_bytes
    }

    fn find_table_pos(&self, key: &ObjectKey) -> Option<(usize, u32)> {
        let mut pos = key.table_hash() & self.mask;
        for _ in 0..=self.mask {
            let idx = self.table[pos];
            if idx == NONE_IDX {
                return None;
            }
            if self.nodes[idx as usize].key == *key {
                return Some((pos, idx));
            }
            pos = (pos + 1) & self.mask;
        }
        None
    }

    fn table_insert(&mut self, key: ObjectKey, node_idx: u32) {
        let mut pos = key.table_hash() & self.mask;
        for _ in 0..=self.mask {
            if self.table[pos] == NONE_IDX {
                self.table[pos] = node_idx;
                return;
            }
            pos = (pos + 1) & self.mask;
        }
        unreachable!("open-addressed object table exceeded load factor");
    }

    fn table_remove_at(&mut self, pos: usize) {
        let mut hole = pos;
        let mut cur = (hole + 1) & self.mask;
        while self.table[cur] != NONE_IDX {
            let idx = self.table[cur] as usize;
            let home = self.nodes[idx].key.table_hash() & self.mask;
            let dist_cur = cur.wrapping_sub(home) & self.mask;
            let dist_hole = cur.wrapping_sub(hole) & self.mask;
            if dist_cur >= dist_hole {
                self.table[hole] = self.table[cur];
                hole = cur;
            }
            cur = (cur + 1) & self.mask;
        }
        self.table[hole] = NONE_IDX;
    }

    fn unlink_lru(&mut self, idx: u32) {
        let prev = self.nodes[idx as usize].prev;
        let next = self.nodes[idx as usize].next;
        if prev == NONE_IDX {
            self.head = next;
        } else {
            self.nodes[prev as usize].next = next;
        }
        if next == NONE_IDX {
            self.tail = prev;
        } else {
            self.nodes[next as usize].prev = prev;
        }
        self.nodes[idx as usize].prev = NONE_IDX;
        self.nodes[idx as usize].next = NONE_IDX;
    }

    fn push_front_lru(&mut self, idx: u32) {
        let old_head = self.head;
        self.nodes[idx as usize].prev = NONE_IDX;
        self.nodes[idx as usize].next = old_head;
        if old_head == NONE_IDX {
            self.tail = idx;
        } else {
            self.nodes[old_head as usize].prev = idx;
        }
        self.head = idx;
    }

    fn recycle_node(&mut self, idx: u32) {
        self.nodes[idx as usize] = ObjectNode::empty();
        self.nodes[idx as usize].next = self.free_head;
        self.free_head = idx;
    }

    pub fn contains(&self, key: &ObjectKey) -> Option<u64> {
        let (_, idx) = self.find_table_pos(key)?;
        Some(self.nodes[idx as usize].bytes)
    }

    pub fn contains_is_head(&self, key: &ObjectKey) -> Option<(u64, bool)> {
        let (_, idx) = self.find_table_pos(key)?;
        Some((self.nodes[idx as usize].bytes, idx == self.head))
    }

    pub fn touch(&mut self, key: &ObjectKey) -> Option<u64> {
        let (_, idx) = self.find_table_pos(key)?;
        if idx != self.head {
            self.unlink_lru(idx);
            self.push_front_lru(idx);
        }
        Some(self.nodes[idx as usize].bytes)
    }

    pub fn pin(&mut self, key: &ObjectKey) -> bool {
        let Some((_, idx)) = self.find_table_pos(key) else {
            return false;
        };
        let node = &mut self.nodes[idx as usize];
        node.pin_count = node.pin_count.saturating_add(1);
        true
    }

    pub fn unpin(&mut self, key: &ObjectKey) -> bool {
        let Some((_, idx)) = self.find_table_pos(key) else {
            return false;
        };
        let node = &mut self.nodes[idx as usize];
        node.pin_count = node.pin_count.saturating_sub(1);
        true
    }

    pub fn evict_one(&mut self) -> Option<EvictedObject> {
        let mut cursor = self.tail;
        while cursor != NONE_IDX && self.nodes[cursor as usize].pin_count > 0 {
            cursor = self.nodes[cursor as usize].prev;
        }
        let victim = cursor;
        if victim == NONE_IDX {
            return None;
        }
        let key = self.nodes[victim as usize].key;
        let bytes = self.nodes[victim as usize].bytes;
        let (table_pos, found_idx) = self.find_table_pos(&key).expect("lru victim in object table");
        assert_eq!(found_idx, victim);
        self.table_remove_at(table_pos);
        self.unlink_lru(victim);
        self.recycle_node(victim);
        self.entries -= 1;
        self.bytes -= bytes;
        Some(EvictedObject { key, bytes })
    }

    pub fn put(
        &mut self,
        key: ObjectKey,
        size_bytes: u64,
        total_max_bytes: u64,
        evicted: &mut Vec<EvictedObject>,
    ) -> Result<PutOutcome, Refusal> {
        if size_bytes > total_max_bytes {
            return Err(Refusal::ObjectTooLarge {
                bytes: size_bytes,
                max_bytes: total_max_bytes,
            });
        }
        if self.entries_max == 0 {
            return Err(Refusal::Full);
        }
        if let Some((_, idx)) = self.find_table_pos(&key) {
            let previous_bytes = self.nodes[idx as usize].bytes;
            if previous_bytes != size_bytes {
                self.bytes = self.bytes - previous_bytes + size_bytes;
                self.nodes[idx as usize].bytes = size_bytes;
            }
            self.unlink_lru(idx);
            self.push_front_lru(idx);
            while self.bytes > self.max_bytes && self.entries > 1 {
                let victim = self.tail;
                if victim == idx {
                    break;
                }
                if let Some(removed) = self.evict_one() {
                    evicted.push(removed);
                } else {
                    break;
                }
            }
            return Ok(PutOutcome::Existing { previous_bytes });
        }
        let target_budget = self.max_bytes;
        while self.entries >= self.entries_max as u64 || (self.bytes.saturating_add(size_bytes) > target_budget && self.entries > 0) {
            match self.evict_one() {
                Some(removed) => evicted.push(removed),
                None => {
                    if self.entries >= self.entries_max as u64 {
                        return Err(Refusal::Full);
                    }
                    break;
                }
            }
        }
        let idx = if self.free_head != NONE_IDX {
            let recycled = self.free_head;
            self.free_head = self.nodes[recycled as usize].next;
            recycled
        } else {
            let next_idx = u32::try_from(self.nodes.len()).expect("node index fits u32");
            self.nodes.push(ObjectNode::empty());
            next_idx
        };
        self.nodes[idx as usize] = ObjectNode {
            key,
            bytes: size_bytes,
            pin_count: 0,
            prev: NONE_IDX,
            next: NONE_IDX,
            occupied: true,
        };
        self.table_insert(key, idx);
        self.push_front_lru(idx);
        self.entries += 1;
        self.bytes = self.bytes.saturating_add(size_bytes);
        Ok(PutOutcome::Inserted)
    }

    pub fn remove(&mut self, key: &ObjectKey) -> Option<u64> {
        let (table_pos, idx) = self.find_table_pos(key)?;
        let bytes = self.nodes[idx as usize].bytes;
        self.table_remove_at(table_pos);
        self.unlink_lru(idx);
        self.recycle_node(idx);
        self.entries -= 1;
        self.bytes -= bytes;
        Some(bytes)
    }

    pub fn check(&self) {
        assert!(self.entries <= self.entries_max as u64);
        assert!(self.table.len().is_power_of_two());
        assert_eq!(self.mask, self.table.len() - 1);
        let mut table_count = 0u64;
        let mut table_bytes = 0u64;
        for (pos, &idx) in self.table.iter().enumerate() {
            if idx == NONE_IDX {
                continue;
            }
            let node = &self.nodes[idx as usize];
            assert!(node.occupied);
            let (found_pos, found_idx) = self.find_table_pos(&node.key).expect("object entry reachable");
            assert_eq!(found_pos, pos);
            assert_eq!(found_idx, idx);
            table_count += 1;
            table_bytes = table_bytes.saturating_add(node.bytes);
        }
        assert_eq!(table_count, self.entries);
        assert_eq!(table_bytes, self.bytes);
        let mut lru_count = 0u64;
        let mut lru_bytes = 0u64;
        let mut cur = self.head;
        let mut prev = NONE_IDX;
        while cur != NONE_IDX {
            let node = &self.nodes[cur as usize];
            assert!(node.occupied);
            assert_eq!(node.prev, prev);
            lru_count += 1;
            lru_bytes = lru_bytes.saturating_add(node.bytes);
            assert!(lru_count <= self.entries);
            prev = cur;
            cur = node.next;
        }
        assert_eq!(prev, self.tail);
        assert_eq!(lru_count, self.entries);
        assert_eq!(lru_bytes, self.bytes);
    }
}

struct FlightSlot {
    key: FlightKey,
    waiters: u64,
    occupied: bool,
    next_free: u32,
}

impl FlightSlot {
    fn empty() -> Self {
        FlightSlot {
            key: FlightKey {
                kind: FlightKind::Blob,
                primary: ZERO_DIGEST,
                secondary: ZERO_DIGEST,
            },
            waiters: 0,
            occupied: false,
            next_free: NONE_IDX,
        }
    }
}

pub struct FlightShard {
    table: Vec<u32>,
    mask: usize,
    slots: Vec<FlightSlot>,
    slots_max: usize,
    len: usize,
    free_head: u32,
}

impl FlightShard {
    pub fn new(slots_max: usize) -> Self {
        assert!(slots_max <= FLIGHT_SLOTS_PER_SHARD_MAX);
        let cap = table_cap_for(slots_max);
        FlightShard {
            table: vec![NONE_IDX; cap],
            mask: cap - 1,
            slots: Vec::new(),
            slots_max,
            len: 0,
            free_head: NONE_IDX,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn find_table_pos(&self, key: &FlightKey) -> Option<(usize, u32)> {
        let mut pos = key.table_hash() & self.mask;
        for _ in 0..=self.mask {
            let idx = self.table[pos];
            if idx == NONE_IDX {
                return None;
            }
            if self.slots[idx as usize].key == *key {
                return Some((pos, idx));
            }
            pos = (pos + 1) & self.mask;
        }
        None
    }

    fn table_insert(&mut self, key: FlightKey, slot_idx: u32) {
        let mut pos = key.table_hash() & self.mask;
        for _ in 0..=self.mask {
            if self.table[pos] == NONE_IDX {
                self.table[pos] = slot_idx;
                return;
            }
            pos = (pos + 1) & self.mask;
        }
        unreachable!("open-addressed flight table exceeded load factor");
    }

    fn table_remove_at(&mut self, pos: usize) {
        let mut hole = pos;
        let mut cur = (hole + 1) & self.mask;
        while self.table[cur] != NONE_IDX {
            let idx = self.table[cur] as usize;
            let home = self.slots[idx].key.table_hash() & self.mask;
            let dist_cur = cur.wrapping_sub(home) & self.mask;
            let dist_hole = cur.wrapping_sub(hole) & self.mask;
            if dist_cur >= dist_hole {
                self.table[hole] = self.table[cur];
                hole = cur;
            }
            cur = (cur + 1) & self.mask;
        }
        self.table[hole] = NONE_IDX;
    }

    pub fn in_flight(&self, key: &FlightKey) -> bool {
        self.find_table_pos(key).is_some()
    }

    pub fn plan(&mut self, key: FlightKey, local: bool) -> Result<FlightStep, Refusal> {
        if local {
            return Ok(FlightStep::Local);
        }
        if let Some((_, idx)) = self.find_table_pos(&key)
            && !armed(Canary::TierSkipsCoalescing)
        {
            self.slots[idx as usize].waiters += 1;
            return Ok(FlightStep::Wait);
        }
        if self.find_table_pos(&key).is_some() {
            return Ok(FlightStep::Fetch);
        }
        if self.len >= self.slots_max {
            return Err(Refusal::FlightsFull);
        }
        let idx = if self.free_head != NONE_IDX {
            let recycled = self.free_head;
            self.free_head = self.slots[recycled as usize].next_free;
            recycled
        } else {
            let next_idx = u32::try_from(self.slots.len()).expect("flight index fits u32");
            self.slots.push(FlightSlot::empty());
            next_idx
        };
        self.slots[idx as usize] = FlightSlot {
            key,
            waiters: 0,
            occupied: true,
            next_free: NONE_IDX,
        };
        self.table_insert(key, idx);
        self.len += 1;
        Ok(FlightStep::Fetch)
    }

    pub fn finish(&mut self, key: &FlightKey) -> u64 {
        let Some((pos, idx)) = self.find_table_pos(key) else {
            assert!(armed(Canary::TierSkipsCoalescing), "a finished fetch was in flight");
            return 0;
        };
        let waiters = self.slots[idx as usize].waiters;
        self.table_remove_at(pos);
        self.slots[idx as usize] = FlightSlot::empty();
        self.slots[idx as usize].next_free = self.free_head;
        self.free_head = idx;
        self.len -= 1;
        waiters
    }

    pub fn check(&self) {
        assert!(self.len <= self.slots_max);
        let mut count = 0usize;
        for (pos, &idx) in self.table.iter().enumerate() {
            if idx == NONE_IDX {
                continue;
            }
            let slot = &self.slots[idx as usize];
            assert!(slot.occupied);
            let (found_pos, found_idx) = self.find_table_pos(&slot.key).expect("flight reachable");
            assert_eq!(found_pos, pos);
            assert_eq!(found_idx, idx);
            count += 1;
        }
        assert_eq!(count, self.len);
    }
}

#[derive(Clone, Copy)]
struct LeaseSlot {
    key: Digest,
    holder: u128,
    ttl_ms: u64,
    expires_ms: u64,
    touched_ms: u64,
    held_ms: u64,
    occupied: bool,
    next_free: u32,
}

impl LeaseSlot {
    fn empty() -> Self {
        LeaseSlot {
            key: ZERO_DIGEST,
            holder: 0,
            ttl_ms: 0,
            expires_ms: 0,
            touched_ms: 0,
            held_ms: 0,
            occupied: false,
            next_free: NONE_IDX,
        }
    }

    fn remaining(&self, now_ms: u64) -> u64 {
        if armed(Canary::MeetLeaseNeverExpires) {
            return self.ttl_ms;
        }
        self.expires_ms.saturating_sub(now_ms).min(self.ttl_ms)
    }
}

pub struct LeaseShard {
    table: Vec<u32>,
    mask: usize,
    slots: Vec<LeaseSlot>,
    slots_max: usize,
    len: usize,
    free_head: u32,
}

impl LeaseShard {
    pub fn new(slots_max: usize) -> Self {
        assert!(slots_max <= LEASE_SLOTS_PER_SHARD_MAX);
        let cap = table_cap_for(slots_max);
        LeaseShard {
            table: vec![NONE_IDX; cap],
            mask: cap - 1,
            slots: Vec::new(),
            slots_max,
            len: 0,
            free_head: NONE_IDX,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn find_table_pos(&self, key: &Digest) -> Option<(usize, u32)> {
        let mut pos = digest_table_hash(key) & self.mask;
        for _ in 0..=self.mask {
            let idx = self.table[pos];
            if idx == NONE_IDX {
                return None;
            }
            if self.slots[idx as usize].key == *key {
                return Some((pos, idx));
            }
            pos = (pos + 1) & self.mask;
        }
        None
    }

    fn table_insert(&mut self, key: &Digest, slot_idx: u32) {
        let mut pos = digest_table_hash(key) & self.mask;
        for _ in 0..=self.mask {
            if self.table[pos] == NONE_IDX {
                self.table[pos] = slot_idx;
                return;
            }
            pos = (pos + 1) & self.mask;
        }
        unreachable!("open-addressed lease table exceeded load factor");
    }

    fn table_remove_at(&mut self, pos: usize) {
        let mut hole = pos;
        let mut cur = (hole + 1) & self.mask;
        while self.table[cur] != NONE_IDX {
            let idx = self.table[cur] as usize;
            let home = digest_table_hash(&self.slots[idx].key) & self.mask;
            let dist_cur = cur.wrapping_sub(home) & self.mask;
            let dist_hole = cur.wrapping_sub(hole) & self.mask;
            if dist_cur >= dist_hole {
                self.table[hole] = self.table[cur];
                hole = cur;
            }
            cur = (cur + 1) & self.mask;
        }
        self.table[hole] = NONE_IDX;
    }

    fn remove_at(&mut self, pos: usize, idx: u32) {
        self.table_remove_at(pos);
        self.slots[idx as usize] = LeaseSlot::empty();
        self.slots[idx as usize].next_free = self.free_head;
        self.free_head = idx;
        self.len -= 1;
    }

    fn sweep_expired(&mut self, now_ms: u64) {
        let mut pos = 0usize;
        while pos < self.table.len() {
            let idx = self.table[pos];
            if idx != NONE_IDX && self.slots[idx as usize].remaining(now_ms) == 0 {
                self.remove_at(pos, idx);
                continue;
            }
            pos += 1;
        }
    }

    fn insert_or_update(&mut self, key: Digest, holder: u128, ttl_ms: u64, held_ms: u64, now_ms: u64) -> Answer {
        if let Some((_, idx)) = self.find_table_pos(&key) {
            self.slots[idx as usize] = LeaseSlot {
                key,
                holder,
                ttl_ms,
                expires_ms: now_ms.saturating_add(ttl_ms),
                touched_ms: now_ms,
                held_ms,
                occupied: true,
                next_free: NONE_IDX,
            };
            return Answer::Granted { ttl_ms };
        }
        let idx = if self.free_head != NONE_IDX {
            let recycled = self.free_head;
            self.free_head = self.slots[recycled as usize].next_free;
            recycled
        } else {
            let next_idx = u32::try_from(self.slots.len()).expect("lease index fits u32");
            self.slots.push(LeaseSlot::empty());
            next_idx
        };
        self.slots[idx as usize] = LeaseSlot {
            key,
            holder,
            ttl_ms,
            expires_ms: now_ms.saturating_add(ttl_ms),
            touched_ms: now_ms,
            held_ms,
            occupied: true,
            next_free: NONE_IDX,
        };
        self.table_insert(&key, idx);
        self.len += 1;
        assert!(self.len <= self.slots_max);
        Answer::Granted { ttl_ms }
    }

    pub fn decide(&mut self, key: &Digest, ask: &Ask, now_ms: u64) -> Answer {
        assert!(ask.holder != 0, "a lease holder is never 0");
        let ttl_ms = ask.ttl_ms.clamp(MEET_TTL_MILLISECONDS_MIN, MEET_TTL_MILLISECONDS_MAX);
        let live = if let Some((pos, idx)) = self.find_table_pos(key) {
            let left_ms = self.slots[idx as usize].remaining(now_ms);
            if left_ms == 0 {
                self.remove_at(pos, idx);
                None
            } else {
                let slot = &mut self.slots[idx as usize];
                let interval_ms = now_ms.saturating_sub(slot.touched_ms).min(slot.ttl_ms);
                slot.held_ms = slot.held_ms.saturating_add(interval_ms);
                slot.touched_ms = now_ms;
                slot.expires_ms = now_ms.saturating_add(left_ms);
                Some((pos, idx, *slot))
            }
        } else {
            None
        };
        let answer = match (ask.verb, live) {
            (Verb::Release, Some((pos, idx, entry))) if entry.holder == ask.holder => {
                self.remove_at(pos, idx);
                Answer::Released
            }
            (Verb::Release, _) => Answer::Released,
            (Verb::Renew, None) if !armed(Canary::MeetRenewRecreatesLease) => Answer::Lost,
            (Verb::Claim | Verb::Renew, Some((_, _, entry))) if entry.holder != ask.holder && !armed(Canary::MeetTwoLiveHolders) => {
                match ask.verb {
                    Verb::Claim => Answer::Held {
                        retry_ms: entry
                            .remaining(now_ms)
                            .clamp(MEET_POLL_MILLISECONDS_MIN, MEET_POLL_MILLISECONDS_MAX),
                    },
                    _ => Answer::Lost,
                }
            }
            (Verb::Claim | Verb::Renew, Some((_, _, entry))) if entry.holder == ask.holder => {
                if entry.held_ms >= MEET_HOLD_MILLISECONDS_MAX {
                    Answer::Lost
                } else {
                    self.insert_or_update(*key, ask.holder, ttl_ms, entry.held_ms, now_ms)
                }
            }
            (Verb::Claim | Verb::Renew, _) => {
                if self.len >= self.slots_max {
                    self.sweep_expired(now_ms);
                }
                if self.len < self.slots_max {
                    self.insert_or_update(*key, ask.holder, ttl_ms, 0, now_ms)
                } else {
                    Answer::Full
                }
            }
        };
        if let Answer::Granted { ttl_ms } = answer {
            assert!((MEET_TTL_MILLISECONDS_MIN..=MEET_TTL_MILLISECONDS_MAX).contains(&ttl_ms));
        }
        answer
    }

    pub fn check(&self) {
        assert!(self.len <= self.slots_max);
        let mut count = 0usize;
        for (pos, &idx) in self.table.iter().enumerate() {
            if idx == NONE_IDX {
                continue;
            }
            let slot = &self.slots[idx as usize];
            assert!(slot.occupied);
            assert_ne!(slot.holder, 0);
            assert!((MEET_TTL_MILLISECONDS_MIN..=MEET_TTL_MILLISECONDS_MAX).contains(&slot.ttl_ms));
            let (found_pos, found_idx) = self.find_table_pos(&slot.key).expect("lease reachable");
            assert_eq!(found_pos, pos);
            assert_eq!(found_idx, idx);
            count += 1;
        }
        assert_eq!(count, self.len);
    }
}

struct FreshSlot {
    pre_key: Digest,
    refreshed_ms: u64,
    occupied: bool,
    next_free: u32,
}

impl FreshSlot {
    fn empty() -> Self {
        FreshSlot {
            pre_key: ZERO_DIGEST,
            refreshed_ms: 0,
            occupied: false,
            next_free: NONE_IDX,
        }
    }
}

pub struct FreshnessShard {
    table: Vec<u32>,
    mask: usize,
    slots: Vec<FreshSlot>,
    slots_max: usize,
    len: usize,
    free_head: u32,
}

impl FreshnessShard {
    pub fn new(slots_max: usize) -> Self {
        assert!(slots_max <= FRESH_SLOTS_PER_SHARD_MAX);
        let cap = table_cap_for(slots_max);
        FreshnessShard {
            table: vec![NONE_IDX; cap],
            mask: cap - 1,
            slots: Vec::new(),
            slots_max,
            len: 0,
            free_head: NONE_IDX,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn find_table_pos(&self, pre_key: &Digest) -> Option<(usize, u32)> {
        let mut pos = digest_table_hash(pre_key) & self.mask;
        for _ in 0..=self.mask {
            let idx = self.table[pos];
            if idx == NONE_IDX {
                return None;
            }
            if self.slots[idx as usize].pre_key == *pre_key {
                return Some((pos, idx));
            }
            pos = (pos + 1) & self.mask;
        }
        None
    }

    fn table_insert(&mut self, pre_key: &Digest, slot_idx: u32) {
        let mut pos = digest_table_hash(pre_key) & self.mask;
        for _ in 0..=self.mask {
            if self.table[pos] == NONE_IDX {
                self.table[pos] = slot_idx;
                return;
            }
            pos = (pos + 1) & self.mask;
        }
        unreachable!("open-addressed freshness table exceeded load factor");
    }

    fn table_remove_at(&mut self, pos: usize) {
        let mut hole = pos;
        let mut cur = (hole + 1) & self.mask;
        while self.table[cur] != NONE_IDX {
            let idx = self.table[cur] as usize;
            let home = digest_table_hash(&self.slots[idx].pre_key) & self.mask;
            let dist_cur = cur.wrapping_sub(home) & self.mask;
            let dist_hole = cur.wrapping_sub(hole) & self.mask;
            if dist_cur >= dist_hole {
                self.table[hole] = self.table[cur];
                hole = cur;
            }
            cur = (cur + 1) & self.mask;
        }
        self.table[hole] = NONE_IDX;
    }

    fn remove_at(&mut self, pos: usize, idx: u32) {
        self.table_remove_at(pos);
        self.slots[idx as usize] = FreshSlot::empty();
        self.slots[idx as usize].next_free = self.free_head;
        self.free_head = idx;
        self.len -= 1;
    }

    pub fn fresh(&self, pre_key: &Digest, now_ms: u64) -> bool {
        self.find_table_pos(pre_key)
            .is_some_and(|(_, idx)| now_ms.saturating_sub(self.slots[idx as usize].refreshed_ms) < LOOKUP_FRESH_MS)
    }

    pub fn refreshed(&mut self, pre_key: &Digest, now_ms: u64) {
        if let Some((_, idx)) = self.find_table_pos(pre_key) {
            self.slots[idx as usize].refreshed_ms = now_ms;
            return;
        }
        if self.slots_max == 0 {
            return;
        }
        if self.len >= self.slots_max {
            let mut pos = 0usize;
            while pos < self.table.len() {
                let idx = self.table[pos];
                if idx != NONE_IDX && now_ms.saturating_sub(self.slots[idx as usize].refreshed_ms) >= LOOKUP_FRESH_MS {
                    self.remove_at(pos, idx);
                    continue;
                }
                pos += 1;
            }
            if self.len >= self.slots_max {
                self.clear();
            }
        }
        let idx = if self.free_head != NONE_IDX {
            let recycled = self.free_head;
            self.free_head = self.slots[recycled as usize].next_free;
            recycled
        } else {
            let next_idx = u32::try_from(self.slots.len()).expect("fresh index fits u32");
            self.slots.push(FreshSlot::empty());
            next_idx
        };
        self.slots[idx as usize] = FreshSlot {
            pre_key: *pre_key,
            refreshed_ms: now_ms,
            occupied: true,
            next_free: NONE_IDX,
        };
        self.table_insert(pre_key, idx);
        self.len += 1;
        assert!(self.len <= self.slots_max);
    }

    pub fn forget(&mut self, pre_key: &Digest) {
        if let Some((pos, idx)) = self.find_table_pos(pre_key) {
            self.remove_at(pos, idx);
        }
    }

    fn clear(&mut self) {
        self.table.fill(NONE_IDX);
        self.slots.clear();
        self.len = 0;
        self.free_head = NONE_IDX;
    }

    pub fn check(&self) {
        assert!(self.len <= self.slots_max);
        let mut count = 0usize;
        for (pos, &idx) in self.table.iter().enumerate() {
            if idx == NONE_IDX {
                continue;
            }
            let slot = &self.slots[idx as usize];
            assert!(slot.occupied);
            let (found_pos, found_idx) = self.find_table_pos(&slot.pre_key).expect("fresh entry reachable");
            assert_eq!(found_pos, pos);
            assert_eq!(found_idx, idx);
            count += 1;
        }
        assert_eq!(count, self.len);
    }
}

struct HotNode {
    key: ObjectKey,
    payload: Option<Arc<[u8]>>,
    bytes: u64,
    prev: u32,
    next: u32,
    occupied: bool,
}

impl HotNode {
    fn empty() -> Self {
        HotNode {
            key: ObjectKey {
                kind: ObjectKind::Blob,
                primary: ZERO_DIGEST,
                secondary: ZERO_DIGEST,
            },
            payload: None,
            bytes: 0,
            prev: NONE_IDX,
            next: NONE_IDX,
            occupied: false,
        }
    }
}

pub struct HotCacheShard {
    table: Vec<u32>,
    mask: usize,
    nodes: Vec<HotNode>,
    entries_max: usize,
    max_bytes: u64,
    entries: u64,
    bytes: u64,
    head: u32,
    tail: u32,
    free_head: u32,
}

impl HotCacheShard {
    pub fn new(entries_max: usize, max_bytes: u64) -> Self {
        assert!(entries_max <= HOT_CACHE_SLOTS_PER_SHARD_MAX);
        let cap = table_cap_for(entries_max);
        HotCacheShard {
            table: vec![NONE_IDX; cap],
            mask: cap - 1,
            nodes: Vec::new(),
            entries_max,
            max_bytes,
            entries: 0,
            bytes: 0,
            head: NONE_IDX,
            tail: NONE_IDX,
            free_head: NONE_IDX,
        }
    }

    pub fn entries(&self) -> u64 {
        self.entries
    }

    pub fn bytes(&self) -> u64 {
        self.bytes
    }

    pub fn max_bytes(&self) -> u64 {
        self.max_bytes
    }

    fn find_table_pos(&self, key: &ObjectKey) -> Option<(usize, u32)> {
        let mut pos = key.table_hash() & self.mask;
        for _ in 0..=self.mask {
            let idx = self.table[pos];
            if idx == NONE_IDX {
                return None;
            }
            if self.nodes[idx as usize].key == *key {
                return Some((pos, idx));
            }
            pos = (pos + 1) & self.mask;
        }
        None
    }

    fn table_insert(&mut self, key: ObjectKey, node_idx: u32) {
        let mut pos = key.table_hash() & self.mask;
        for _ in 0..=self.mask {
            if self.table[pos] == NONE_IDX {
                self.table[pos] = node_idx;
                return;
            }
            pos = (pos + 1) & self.mask;
        }
        unreachable!("open-addressed hot cache table exceeded load factor");
    }

    fn table_remove_at(&mut self, pos: usize) {
        let mut hole = pos;
        let mut cur = (hole + 1) & self.mask;
        while self.table[cur] != NONE_IDX {
            let idx = self.table[cur] as usize;
            let home = self.nodes[idx].key.table_hash() & self.mask;
            let dist_cur = cur.wrapping_sub(home) & self.mask;
            let dist_hole = cur.wrapping_sub(hole) & self.mask;
            if dist_cur >= dist_hole {
                self.table[hole] = self.table[cur];
                hole = cur;
            }
            cur = (cur + 1) & self.mask;
        }
        self.table[hole] = NONE_IDX;
    }

    fn unlink_lru(&mut self, idx: u32) {
        let prev = self.nodes[idx as usize].prev;
        let next = self.nodes[idx as usize].next;
        if prev == NONE_IDX {
            self.head = next;
        } else {
            self.nodes[prev as usize].next = next;
        }
        if next == NONE_IDX {
            self.tail = prev;
        } else {
            self.nodes[next as usize].prev = prev;
        }
        self.nodes[idx as usize].prev = NONE_IDX;
        self.nodes[idx as usize].next = NONE_IDX;
    }

    fn push_front_lru(&mut self, idx: u32) {
        let old_head = self.head;
        self.nodes[idx as usize].prev = NONE_IDX;
        self.nodes[idx as usize].next = old_head;
        if old_head == NONE_IDX {
            self.tail = idx;
        } else {
            self.nodes[old_head as usize].prev = idx;
        }
        self.head = idx;
    }

    fn recycle_node(&mut self, idx: u32) {
        self.nodes[idx as usize] = HotNode::empty();
        self.nodes[idx as usize].next = self.free_head;
        self.free_head = idx;
    }

    fn evict_one(&mut self) -> Option<u64> {
        let victim = self.tail;
        if victim == NONE_IDX {
            return None;
        }
        let key = self.nodes[victim as usize].key;
        let bytes = self.nodes[victim as usize].bytes;
        let (table_pos, found_idx) = self.find_table_pos(&key).expect("lru tail in hot cache table");
        assert_eq!(found_idx, victim);
        self.table_remove_at(table_pos);
        self.unlink_lru(victim);
        self.recycle_node(victim);
        self.entries -= 1;
        self.bytes -= bytes;
        Some(bytes)
    }

    pub fn get_peek(&self, key: &ObjectKey) -> Option<(Arc<[u8]>, bool)> {
        let (_, idx) = self.find_table_pos(key)?;
        let node = &self.nodes[idx as usize];
        Some((node.payload.as_ref()?.clone(), idx == self.head))
    }

    pub fn touch_only(&mut self, key: &ObjectKey) {
        if let Some((_, idx)) = self.find_table_pos(key)
            && idx != self.head
        {
            self.unlink_lru(idx);
            self.push_front_lru(idx);
        }
    }

    pub fn get_touch(&mut self, key: &ObjectKey) -> Option<Arc<[u8]>> {
        let (_, idx) = self.find_table_pos(key)?;
        if idx != self.head {
            self.unlink_lru(idx);
            self.push_front_lru(idx);
        }
        self.nodes[idx as usize].payload.clone()
    }

    pub fn put(&mut self, key: ObjectKey, payload: Arc<[u8]>) -> bool {
        let size_bytes = payload.len() as u64;
        let budget_canary = armed(Canary::CasHotCacheBudgetExceeded);
        if self.entries_max == 0
            || self.max_bytes == 0
            || payload.len() > HOT_CACHE_ENTRY_BYTES_MAX
            || (!budget_canary && size_bytes > self.max_bytes)
        {
            return false;
        }
        if let Some((_, idx)) = self.find_table_pos(&key) {
            let previous_bytes = self.nodes[idx as usize].bytes;
            self.nodes[idx as usize].payload = Some(payload);
            self.nodes[idx as usize].bytes = size_bytes;
            self.bytes = self.bytes - previous_bytes + size_bytes;
            if idx != self.head {
                self.unlink_lru(idx);
                self.push_front_lru(idx);
            }
            while !budget_canary && self.bytes > self.max_bytes && self.entries > 1 {
                if self.tail == idx {
                    break;
                }
                if self.evict_one().is_none() {
                    break;
                }
            }
            return true;
        }
        while self.entries >= self.entries_max as u64
            || (!budget_canary && self.bytes.saturating_add(size_bytes) > self.max_bytes && self.entries > 0)
        {
            if self.evict_one().is_none() {
                return false;
            }
        }
        let idx = if self.free_head != NONE_IDX {
            let recycled = self.free_head;
            self.free_head = self.nodes[recycled as usize].next;
            recycled
        } else {
            let next_idx = u32::try_from(self.nodes.len()).expect("hot cache index fits u32");
            self.nodes.push(HotNode::empty());
            next_idx
        };
        self.nodes[idx as usize] = HotNode {
            key,
            payload: Some(payload),
            bytes: size_bytes,
            prev: NONE_IDX,
            next: NONE_IDX,
            occupied: true,
        };
        self.table_insert(key, idx);
        self.push_front_lru(idx);
        self.entries += 1;
        self.bytes = self.bytes.saturating_add(size_bytes);
        true
    }

    pub fn remove(&mut self, key: &ObjectKey) -> Option<u64> {
        let (table_pos, idx) = self.find_table_pos(key)?;
        let bytes = self.nodes[idx as usize].bytes;
        self.table_remove_at(table_pos);
        self.unlink_lru(idx);
        self.recycle_node(idx);
        self.entries -= 1;
        self.bytes -= bytes;
        Some(bytes)
    }

    pub fn iter_keys(&self) -> impl Iterator<Item = ObjectKey> + '_ {
        self.table.iter().filter_map(|&idx| {
            if idx == NONE_IDX {
                None
            } else {
                Some(self.nodes[idx as usize].key)
            }
        })
    }

    pub fn check(&self) {
        assert!(self.entries <= self.entries_max as u64);
        assert!(self.bytes <= self.max_bytes);
        assert!(self.table.len().is_power_of_two());
        assert_eq!(self.mask, self.table.len() - 1);
        let mut table_count = 0u64;
        let mut table_bytes = 0u64;
        for (pos, &idx) in self.table.iter().enumerate() {
            if idx == NONE_IDX {
                continue;
            }
            let node = &self.nodes[idx as usize];
            assert!(node.occupied);
            let payload = node.payload.as_ref().expect("hot cache node has payload");
            assert_eq!(payload.len() as u64, node.bytes);
            assert!(payload.len() <= HOT_CACHE_ENTRY_BYTES_MAX);
            let (found_pos, found_idx) = self.find_table_pos(&node.key).expect("hot cache entry reachable");
            assert_eq!(found_pos, pos);
            assert_eq!(found_idx, idx);
            table_count += 1;
            table_bytes = table_bytes.saturating_add(node.bytes);
        }
        assert_eq!(table_count, self.entries);
        assert_eq!(table_bytes, self.bytes);
        let mut lru_count = 0u64;
        let mut lru_bytes = 0u64;
        let mut cur = self.head;
        let mut prev = NONE_IDX;
        while cur != NONE_IDX {
            let node = &self.nodes[cur as usize];
            assert!(node.occupied);
            assert_eq!(node.prev, prev);
            lru_count += 1;
            lru_bytes = lru_bytes.saturating_add(node.bytes);
            assert!(lru_count <= self.entries);
            prev = cur;
            cur = node.next;
        }
        assert_eq!(prev, self.tail);
        assert_eq!(lru_count, self.entries);
        assert_eq!(lru_bytes, self.bytes);
    }
}

pub fn hot_cache_shard_budget_bytes(total_max_bytes: u64) -> u64 {
    if total_max_bytes == 0 {
        0
    } else if total_max_bytes == u64::MAX {
        u64::MAX
    } else {
        total_max_bytes / SHARD_COUNT as u64
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CasInput {
    LookupManifests { pre_key: Digest },
    SeedManifests { pre_key: Digest, entries: Vec<ManifestEntry> },
    PutObject { object: Object, size_bytes: u64, mtime_ns: u64 },
    GetObject { object: Object },
    HasObject { object: Object },
    DeleteObject { object: Object },
    FlightPlan { object: Object, local: bool },
    FlightFinish { object: Object },
    LeaseDecide { key: Digest, ask: Ask, now_ms: u64 },
    FreshCheck { pre_key: Digest, now_ms: u64 },
    FreshMark { pre_key: Digest, now_ms: u64 },
    FreshForget { pre_key: Digest },
    HotCachePut { object: Object, payload: Arc<[u8]> },
    HotCacheGet { object: Object },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CasEffect {
    EvictObject { object: Object, bytes: u64 },
    NotifyFlightWaiters { object: Object, waiters: u64 },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CasValue {
    ManifestsHit { digests: Vec<Digest>, seeded: bool },
    ManifestsMiss,
    ObjectStored { created: bool },
    ObjectFound { bytes: u64 },
    ObjectMissing,
    ObjectDeleted { removed_bytes: Option<u64> },
    FlightDecision(FlightStep),
    FlightLanded { waiters: u64 },
    LeaseDecision(Answer),
    Fresh(bool),
    HotHit { payload: Arc<[u8]> },
    HotMiss,
    HotStored { cached: bool },
    Ack,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CasOutcome {
    pub value: Result<CasValue, Refusal>,
    pub effects: Vec<CasEffect>,
}

pub fn shard_budget_bytes(total_max_bytes: u64) -> u64 {
    if total_max_bytes == u64::MAX {
        u64::MAX
    } else {
        (total_max_bytes / SHARD_COUNT as u64).max(1)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CacheEpochTable {
    max_namespaces: usize,
    counter: u64,
    epochs: std::collections::BTreeMap<String, String>,
}

impl CacheEpochTable {
    pub fn new(max_namespaces: usize) -> Self {
        assert!(max_namespaces <= CACHE_EPOCH_NAMESPACES_MAX);
        Self {
            max_namespaces: max_namespaces.max(1),
            counter: 1,
            epochs: std::collections::BTreeMap::new(),
        }
    }

    fn make_epoch(&mut self, namespace: &str, seed_ns: u64) -> String {
        let seq = self.counter;
        self.counter = self.counter.saturating_add(1);
        let mut hasher = crate::sha256::Sha256::new();
        hasher.field("nr-cache-epoch-v1", namespace.as_bytes());
        hasher.field("seq", &seq.to_le_bytes());
        hasher.field("seed", &seed_ns.to_le_bytes());
        let hex = hasher.finish().hex();
        format!("ep-{seq:08x}-{}", &hex[..16])
    }

    pub fn get_or_create(&mut self, namespace: &str, seed_ns: u64) -> (String, bool) {
        if let Some(existing) = self.epochs.get(namespace) {
            return (existing.clone(), false);
        }
        if self.epochs.len() >= self.max_namespaces
            && let Some(oldest) = self.epochs.keys().next().cloned()
            && oldest != crate::batch::DEFAULT_NAMESPACE
        {
            self.epochs.remove(&oldest);
        }
        let fresh = self.make_epoch(namespace, seed_ns);
        self.epochs.insert(namespace.to_string(), fresh.clone());
        (fresh, true)
    }

    pub fn rotate(&mut self, namespace: &str, seed_ns: u64) -> (Option<String>, String) {
        let previous = self.epochs.get(namespace).cloned();
        let mut fresh = self.make_epoch(namespace, seed_ns);
        if previous.as_deref() == Some(fresh.as_str()) {
            fresh = self.make_epoch(namespace, seed_ns.wrapping_add(1));
        }
        self.epochs.insert(namespace.to_string(), fresh.clone());
        (previous, fresh)
    }

    pub fn encode_text(&self) -> String {
        use std::fmt::Write as _;
        let mut out = format!("counter={}\n", self.counter);
        for (ns, epoch) in &self.epochs {
            let _ = writeln!(out, "{ns} {epoch}");
        }
        out
    }

    pub fn decode_text(text: &str, max_namespaces: usize) -> Self {
        let mut table = Self::new(max_namespaces);
        for line in text.lines() {
            if let Some(rest) = line.strip_prefix("counter=") {
                if let Ok(counter) = rest.trim().parse::<u64>() {
                    table.counter = counter.max(1);
                }
                continue;
            }
            if let Some((ns, epoch)) = line.split_once(' ')
                && crate::batch::is_valid_namespace(ns)
                && !epoch.trim().is_empty()
                && table.epochs.len() < table.max_namespaces
            {
                table.epochs.insert(ns.to_string(), epoch.trim().to_string());
            }
        }
        table
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct SessionPinEntry {
    expires_at_ms: u64,
    ttl_ms: u64,
    pinned: std::collections::BTreeSet<Digest>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionPinTable {
    max_sessions: usize,
    sessions: std::collections::BTreeMap<String, SessionPinEntry>,
}

impl SessionPinTable {
    pub fn new(max_sessions: usize) -> Self {
        assert!(max_sessions <= SESSION_PIN_SESSIONS_MAX);
        Self {
            max_sessions: max_sessions.max(1),
            sessions: std::collections::BTreeMap::new(),
        }
    }

    pub fn reap_expired(&mut self, now_ms: u64) -> Vec<Digest> {
        let expired: Vec<String> = self
            .sessions
            .iter()
            .filter(|(_, entry)| entry.expires_at_ms <= now_ms)
            .map(|(id, _)| id.clone())
            .collect();
        let mut unpinned = Vec::new();
        for id in expired {
            if let Some(entry) = self.sessions.remove(&id) {
                unpinned.extend(entry.pinned);
            }
        }
        unpinned
    }

    pub fn touch_or_create(&mut self, session_id: &str, now_ms: u64, ttl_ms: u64) -> (bool, u64, Vec<Digest>) {
        let mut released = self.reap_expired(now_ms);
        let bounded_ttl = ttl_ms.clamp(1_000, crate::batch::SESSION_PIN_TTL_MS_MAX);
        let expires_at_ms = now_ms.saturating_add(bounded_ttl);
        if let Some(entry) = self.sessions.get_mut(session_id) {
            entry.expires_at_ms = expires_at_ms;
            entry.ttl_ms = bounded_ttl;
            return (false, bounded_ttl, released);
        }
        if self.sessions.len() >= self.max_sessions
            && let Some(oldest_id) = self
                .sessions
                .iter()
                .min_by_key(|(id, entry)| (entry.expires_at_ms, (*id).clone()))
                .map(|(id, _)| id.clone())
            && let Some(evicted) = self.sessions.remove(&oldest_id)
        {
            released.extend(evicted.pinned);
        }
        self.sessions.insert(
            session_id.to_string(),
            SessionPinEntry {
                expires_at_ms,
                ttl_ms: bounded_ttl,
                pinned: std::collections::BTreeSet::new(),
            },
        );
        (true, bounded_ttl, released)
    }

    pub fn pin_digest(&mut self, session_id: &str, digest: Digest) -> Option<bool> {
        let entry = self.sessions.get_mut(session_id)?;
        if entry.pinned.contains(&digest) {
            return Some(false);
        }
        if entry.pinned.len() >= SESSION_PIN_DIGESTS_PER_SESSION_MAX {
            return None;
        }
        entry.pinned.insert(digest);
        Some(true)
    }

    pub fn clear_all(&mut self) -> Vec<Digest> {
        let mut released = Vec::new();
        for (_, entry) in std::mem::take(&mut self.sessions) {
            released.extend(entry.pinned);
        }
        released
    }
}

pub struct CasCore {
    config: CasConfig,
    manifests: Box<[ManifestShard]>,
    objects: Box<[ObjectShard]>,
    hot_cache: Box<[HotCacheShard]>,
    flights: Box<[FlightShard]>,
    leases: Box<[LeaseShard]>,
    fresh: Box<[FreshnessShard]>,
    cache_epochs: CacheEpochTable,
    session_pins: SessionPinTable,
    total_entries: u64,
    total_bytes: u64,
}

impl CasCore {
    pub fn new(config: CasConfig) -> Self {
        config.validate();
        let per_shard_bytes = shard_budget_bytes(config.max_bytes);
        let effective_hot_bytes = config.hot_cache_bytes_max.min(config.max_bytes);
        let per_hot_shard_bytes = hot_cache_shard_budget_bytes(effective_hot_bytes);
        let manifests = (0..SHARD_COUNT)
            .map(|_| ManifestShard::new(config.manifest_slots_per_shard_max))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let objects = (0..SHARD_COUNT)
            .map(|_| ObjectShard::new(config.object_slots_per_shard_max, per_shard_bytes))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let hot_cache = (0..SHARD_COUNT)
            .map(|_| HotCacheShard::new(config.hot_cache_slots_per_shard_max, per_hot_shard_bytes))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let flights = (0..SHARD_COUNT)
            .map(|_| FlightShard::new(config.flight_slots_per_shard_max))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let leases = (0..SHARD_COUNT)
            .map(|_| LeaseShard::new(config.lease_slots_per_shard_max))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let fresh = (0..SHARD_COUNT)
            .map(|_| FreshnessShard::new(config.fresh_slots_per_shard_max))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let cache_epochs = CacheEpochTable::new(config.cache_epoch_namespaces_max());
        let session_pins = SessionPinTable::new(config.session_pin_sessions_max());
        CasCore {
            config,
            manifests,
            objects,
            hot_cache,
            flights,
            leases,
            fresh,
            cache_epochs,
            session_pins,
            total_entries: 0,
            total_bytes: 0,
        }
    }

    pub fn total_entries(&self) -> u64 {
        self.total_entries
    }

    pub fn total_bytes(&self) -> u64 {
        self.total_bytes
    }

    pub fn hot_cache_entries(&self) -> u64 {
        self.hot_cache.iter().map(HotCacheShard::entries).sum()
    }

    pub fn hot_cache_bytes(&self) -> u64 {
        self.hot_cache.iter().map(HotCacheShard::bytes).sum()
    }

    pub fn config(&self) -> CasConfig {
        self.config
    }

    pub fn cache_epoch(&mut self, namespace: &str, seed_ns: u64) -> String {
        self.cache_epochs.get_or_create(namespace, seed_ns).0
    }

    pub fn rotate_cache_epoch(&mut self, namespace: &str, seed_ns: u64) -> (Option<String>, String) {
        self.cache_epochs.rotate(namespace, seed_ns)
    }

    pub fn session_pins_mut(&mut self) -> &mut SessionPinTable {
        &mut self.session_pins
    }

    pub fn lookup_manifests_into(&self, pre_key: &Digest, out: &mut [Digest]) -> Option<(usize, bool)> {
        let shard = shard_of_digest(pre_key);
        self.manifests[shard].lookup_into(pre_key, out)
    }

    pub fn apply(&mut self, input: CasInput) -> CasOutcome {
        match input {
            CasInput::LookupManifests { pre_key } => {
                let shard = shard_of_digest(&pre_key);
                let mut scratch = [ZERO_DIGEST; MANIFEST_RING_PER_KEY_MAX];
                match self.manifests[shard].lookup_touch_into(&pre_key, &mut scratch) {
                    Some((count, seeded)) => CasOutcome {
                        value: Ok(CasValue::ManifestsHit {
                            digests: scratch[..count].to_vec(),
                            seeded,
                        }),
                        effects: Vec::new(),
                    },
                    None => CasOutcome {
                        value: Ok(CasValue::ManifestsMiss),
                        effects: Vec::new(),
                    },
                }
            }
            CasInput::SeedManifests { pre_key, entries } => {
                let shard = shard_of_digest(&pre_key);
                match self.manifests[shard].seed(pre_key, &entries) {
                    Ok(()) => CasOutcome {
                        value: Ok(CasValue::Ack),
                        effects: Vec::new(),
                    },
                    Err(refusal) => CasOutcome {
                        value: Err(refusal),
                        effects: Vec::new(),
                    },
                }
            }
            CasInput::PutObject {
                object,
                size_bytes,
                mtime_ns,
            } => {
                let Some(key) = ObjectKey::from_object(&object) else {
                    return CasOutcome {
                        value: Err(Refusal::InvalidObject),
                        effects: Vec::new(),
                    };
                };
                let shard_idx = key.shard();
                let mut evicted = Vec::new();
                let outcome = match self.objects[shard_idx].put(key, size_bytes, self.config.max_bytes, &mut evicted) {
                    Ok(outcome) => outcome,
                    Err(refusal) => {
                        return CasOutcome {
                            value: Err(refusal),
                            effects: Vec::new(),
                        };
                    }
                };
                for item in &evicted {
                    self.total_entries -= 1;
                    self.total_bytes -= item.bytes;
                    if !armed(Canary::CasHotCacheGhostEntry) {
                        self.hot_cache[item.key.shard()].remove(&item.key);
                    }
                    if item.key.kind == ObjectKind::Manifest {
                        let m_shard = shard_of_digest(&item.key.primary);
                        self.manifests[m_shard].remove_manifest(&item.key.primary, &item.key.secondary);
                    }
                }
                let created = match outcome {
                    PutOutcome::Inserted => {
                        self.total_entries += 1;
                        self.total_bytes = self.total_bytes.saturating_add(size_bytes);
                        true
                    }
                    PutOutcome::Existing { previous_bytes } => {
                        self.total_bytes = self.total_bytes - previous_bytes + size_bytes;
                        false
                    }
                };
                let mut extra_evicted = Vec::new();
                if self.total_bytes > self.config.max_bytes {
                    let mut cursor = (shard_idx + 1) & SHARD_MASK;
                    let mut rounds = 0usize;
                    while self.total_bytes > self.config.max_bytes && rounds < SHARD_COUNT {
                        if cursor != shard_idx {
                            while self.total_bytes > self.config.max_bytes {
                                match self.objects[cursor].evict_one() {
                                    Some(item) => {
                                        self.total_entries -= 1;
                                        self.total_bytes -= item.bytes;
                                        if !armed(Canary::CasHotCacheGhostEntry) {
                                            self.hot_cache[item.key.shard()].remove(&item.key);
                                        }
                                        if item.key.kind == ObjectKind::Manifest {
                                            let m_shard = shard_of_digest(&item.key.primary);
                                            self.manifests[m_shard].remove_manifest(&item.key.primary, &item.key.secondary);
                                        }
                                        extra_evicted.push(item);
                                    }
                                    None => break,
                                }
                            }
                        }
                        cursor = (cursor + 1) & SHARD_MASK;
                        rounds += 1;
                    }
                }
                if let Object::Manifest(pre_key, manifest) = object {
                    let m_shard = shard_of_digest(&pre_key);
                    let _ = self.manifests[m_shard].record_manifest(pre_key, mtime_ns, manifest, false);
                }
                let mut effects = Vec::with_capacity(evicted.len() + extra_evicted.len());
                for item in evicted.into_iter().chain(extra_evicted) {
                    effects.push(CasEffect::EvictObject {
                        object: item.key.to_object(),
                        bytes: item.bytes,
                    });
                }
                CasOutcome {
                    value: Ok(CasValue::ObjectStored { created }),
                    effects,
                }
            }
            CasInput::GetObject { object } => {
                let Some(key) = ObjectKey::from_object(&object) else {
                    return CasOutcome {
                        value: Err(Refusal::InvalidObject),
                        effects: Vec::new(),
                    };
                };
                let value = match self.objects[key.shard()].touch(&key) {
                    Some(bytes) => CasValue::ObjectFound { bytes },
                    None => CasValue::ObjectMissing,
                };
                CasOutcome {
                    value: Ok(value),
                    effects: Vec::new(),
                }
            }
            CasInput::HasObject { object } => {
                let Some(key) = ObjectKey::from_object(&object) else {
                    return CasOutcome {
                        value: Err(Refusal::InvalidObject),
                        effects: Vec::new(),
                    };
                };
                let value = match self.objects[key.shard()].contains(&key) {
                    Some(bytes) => CasValue::ObjectFound { bytes },
                    None => CasValue::ObjectMissing,
                };
                CasOutcome {
                    value: Ok(value),
                    effects: Vec::new(),
                }
            }
            CasInput::DeleteObject { object } => {
                let Some(key) = ObjectKey::from_object(&object) else {
                    return CasOutcome {
                        value: Err(Refusal::InvalidObject),
                        effects: Vec::new(),
                    };
                };
                let removed = self.objects[key.shard()].remove(&key);
                if !armed(Canary::CasHotCacheGhostEntry) {
                    self.hot_cache[key.shard()].remove(&key);
                }
                if let Some(bytes) = removed {
                    self.total_entries -= 1;
                    self.total_bytes -= bytes;
                }
                if let Object::Manifest(pre_key, manifest) = object {
                    let m_shard = shard_of_digest(&pre_key);
                    self.manifests[m_shard].remove_manifest(&pre_key, &manifest);
                }
                CasOutcome {
                    value: Ok(CasValue::ObjectDeleted { removed_bytes: removed }),
                    effects: Vec::new(),
                }
            }
            CasInput::FlightPlan { object, local } => {
                let key = FlightKey::from_object(&object);
                let result = self.flights[key.shard()].plan(key, local);
                CasOutcome {
                    value: result.map(CasValue::FlightDecision),
                    effects: Vec::new(),
                }
            }
            CasInput::FlightFinish { object } => {
                let key = FlightKey::from_object(&object);
                let waiters = self.flights[key.shard()].finish(&key);
                let effects = if waiters > 0 {
                    vec![CasEffect::NotifyFlightWaiters { object, waiters }]
                } else {
                    Vec::new()
                };
                CasOutcome {
                    value: Ok(CasValue::FlightLanded { waiters }),
                    effects,
                }
            }
            CasInput::LeaseDecide { key, ask, now_ms } => {
                let shard = shard_of_digest(&key);
                let answer = self.leases[shard].decide(&key, &ask, now_ms);
                CasOutcome {
                    value: Ok(CasValue::LeaseDecision(answer)),
                    effects: Vec::new(),
                }
            }
            CasInput::FreshCheck { pre_key, now_ms } => {
                let shard = shard_of_digest(&pre_key);
                CasOutcome {
                    value: Ok(CasValue::Fresh(self.fresh[shard].fresh(&pre_key, now_ms))),
                    effects: Vec::new(),
                }
            }
            CasInput::FreshMark { pre_key, now_ms } => {
                let shard = shard_of_digest(&pre_key);
                self.fresh[shard].refreshed(&pre_key, now_ms);
                CasOutcome {
                    value: Ok(CasValue::Ack),
                    effects: Vec::new(),
                }
            }
            CasInput::FreshForget { pre_key } => {
                let shard = shard_of_digest(&pre_key);
                self.fresh[shard].forget(&pre_key);
                CasOutcome {
                    value: Ok(CasValue::Ack),
                    effects: Vec::new(),
                }
            }
            CasInput::HotCachePut { object, payload } => {
                let Some(key) = ObjectKey::from_object(&object) else {
                    return CasOutcome {
                        value: Err(Refusal::InvalidObject),
                        effects: Vec::new(),
                    };
                };
                let shard_idx = key.shard();
                let cached = if self.objects[shard_idx].contains(&key).is_some() {
                    self.hot_cache[shard_idx].put(key, payload)
                } else {
                    false
                };
                CasOutcome {
                    value: Ok(CasValue::HotStored { cached }),
                    effects: Vec::new(),
                }
            }
            CasInput::HotCacheGet { object } => {
                let Some(key) = ObjectKey::from_object(&object) else {
                    return CasOutcome {
                        value: Err(Refusal::InvalidObject),
                        effects: Vec::new(),
                    };
                };
                let shard_idx = key.shard();
                let value = match self.hot_cache[shard_idx].get_touch(&key) {
                    Some(payload) => CasValue::HotHit { payload },
                    None => CasValue::HotMiss,
                };
                CasOutcome {
                    value: Ok(value),
                    effects: Vec::new(),
                }
            }
        }
    }

    pub fn check(&self) {
        self.config.validate();
        assert_eq!(self.manifests.len(), SHARD_COUNT);
        assert_eq!(self.objects.len(), SHARD_COUNT);
        assert_eq!(self.hot_cache.len(), SHARD_COUNT);
        assert_eq!(self.flights.len(), SHARD_COUNT);
        assert_eq!(self.leases.len(), SHARD_COUNT);
        assert_eq!(self.fresh.len(), SHARD_COUNT);
        let mut entries_sum = 0u64;
        let mut bytes_sum = 0u64;
        let mut hot_bytes_sum = 0u64;
        for shard in 0..SHARD_COUNT {
            self.manifests[shard].check();
            self.objects[shard].check();
            self.hot_cache[shard].check();
            self.flights[shard].check();
            self.leases[shard].check();
            self.fresh[shard].check();
            for key in self.hot_cache[shard].iter_keys() {
                assert!(
                    self.objects[shard].contains(&key).is_some(),
                    "hot cache holds ghost entry absent from object shard"
                );
            }
            entries_sum += self.objects[shard].entries();
            bytes_sum = bytes_sum.saturating_add(self.objects[shard].bytes());
            hot_bytes_sum = hot_bytes_sum.saturating_add(self.hot_cache[shard].bytes());
        }
        assert_eq!(self.total_entries, entries_sum);
        assert_eq!(self.total_bytes, bytes_sum);
        assert!(self.total_bytes <= self.config.max_bytes);
        assert!(hot_bytes_sum <= self.config.hot_cache_bytes_max.min(self.config.max_bytes));
    }
}
