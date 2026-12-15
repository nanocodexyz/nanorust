use crate::{Stats, Violation};
use nanorust::cas_core::{
    CasConfig, CasCore, CasEffect, CasInput, CasValue, FlightStep, HOT_CACHE_ENTRY_BYTES_MAX, ManifestEntry as CoreManifestEntry,
};
use nanorust::meet::{Ask, Verb};
use nanorust::remote::Object;
use nanorust::sha256::{Digest, Sha256, digest};
use nanorust::shard;
use nanorust_sim_core::{Canary, Check, Prng, armed};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

pub const CAS_SHARDS_COUNT: usize = 64;
pub const MANIFEST_RING_ENTRIES_MAX: usize = 8;
pub const SHARD_BYTES_MAX_DEFAULT: u64 = 1024;
pub const SHARD_SLOTS_MAX: usize = 128;
pub const QUEUE_SLOTS_MAX: usize = 6;
pub const LEASE_TTL_TICKS_DEFAULT: u64 = 12;
pub const CLUSTER_NODES_MIN: usize = 3;
pub const CLUSTER_NODES_MAX: usize = 6;
pub const AGENTS_MIN: usize = 4;
pub const AGENTS_MAX: usize = 10;
pub const STEPS_MIN: u64 = 240;
pub const STEPS_MAX: u64 = 380;
pub const PAYLOAD_BYTES_MIN: usize = 96;
pub const PAYLOAD_BYTES_MAX: usize = 320;
pub const PRE_KEYS_MAX: usize = 8;
pub const BLOB_POOL_MAX: usize = 48;

const _: () = assert!(CAS_SHARDS_COUNT.is_power_of_two());
const _: () = assert!(CAS_SHARDS_COUNT == 64);
const _: () = assert!(MANIFEST_RING_ENTRIES_MAX >= 2);
const _: () = assert!(SHARD_SLOTS_MAX >= 16);
const _: () = assert!(QUEUE_SLOTS_MAX >= 2);
const _: () = assert!(LEASE_TTL_TICKS_DEFAULT >= 4);
const _: () = assert!(CLUSTER_NODES_MIN >= 2 && CLUSTER_NODES_MIN <= CLUSTER_NODES_MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Full,
    Partitioned,
    Corrupted,
    Missing,
    CapacityExceeded,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeaseOutcome {
    Granted(u64),
    Renewed(u64),
    HeldByOther(usize),
    Released,
    NotHolder,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FetchPlan {
    Hit,
    Leader,
    Coalesced,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ManifestEntry {
    manifest_key: Digest,
    blob_key: Digest,
    seq_id: u64,
}

#[derive(Clone, Debug)]
struct Slot {
    key: Digest,
    payload: Vec<u8>,
    checksum: Digest,
    pinned: u32,
    prev: Option<usize>,
    next: Option<usize>,
    occupied: bool,
}

impl Slot {
    fn empty() -> Self {
        Self {
            key: Digest([0u8; 32]),
            payload: Vec::new(),
            checksum: Digest([0u8; 32]),
            pinned: 0,
            prev: None,
            next: None,
            occupied: false,
        }
    }
}

#[derive(Clone, Debug)]
struct ReferenceShard {
    blobs: BTreeMap<Digest, Vec<u8>>,
    pins: BTreeMap<Digest, u32>,
    manifests: BTreeMap<Digest, VecDeque<ManifestEntry>>,
    used_bytes: u64,
}

impl ReferenceShard {
    fn new() -> Self {
        Self {
            blobs: BTreeMap::new(),
            pins: BTreeMap::new(),
            manifests: BTreeMap::new(),
            used_bytes: 0,
        }
    }

    fn put_blob(&mut self, key: Digest, payload: Vec<u8>) {
        if let Some(old) = self.blobs.insert(key, payload.clone()) {
            self.used_bytes -= old.len() as u64;
        }
        self.used_bytes += payload.len() as u64;
    }

    fn remove_blob(&mut self, key: &Digest) {
        if let Some(old) = self.blobs.remove(key) {
            self.used_bytes -= old.len() as u64;
            self.pins.remove(key);
            for ring in self.manifests.values_mut() {
                ring.retain(|entry| &entry.blob_key != key);
            }
            self.manifests.retain(|_, ring| !ring.is_empty());
        }
    }

    fn set_pin(&mut self, key: Digest, count: u32) {
        if count == 0 {
            self.pins.remove(&key);
        } else {
            self.pins.insert(key, count);
        }
    }

    fn put_manifest(&mut self, pre_key: Digest, entry: ManifestEntry) {
        let ring = self.manifests.entry(pre_key).or_default();
        ring.retain(|existing| existing.manifest_key != entry.manifest_key);
        ring.push_front(entry);
        while ring.len() > MANIFEST_RING_ENTRIES_MAX {
            ring.pop_back();
        }
    }
}

#[derive(Clone, Debug)]
struct CasShard {
    max_bytes: u64,
    slots: Vec<Slot>,
    free_slots: Vec<usize>,
    index: BTreeMap<Digest, usize>,
    lru_head: Option<usize>,
    lru_tail: Option<usize>,
    used_bytes: u64,
    live_entries: usize,
    manifests: BTreeMap<Digest, VecDeque<ManifestEntry>>,
    reference: ReferenceShard,
}

impl CasShard {
    fn new(max_bytes: u64) -> Self {
        let mut slots = Vec::with_capacity(SHARD_SLOTS_MAX);
        let mut free_slots = Vec::with_capacity(SHARD_SLOTS_MAX);
        for idx in 0..SHARD_SLOTS_MAX {
            slots.push(Slot::empty());
            free_slots.push(SHARD_SLOTS_MAX - 1 - idx);
        }
        Self {
            max_bytes,
            slots,
            free_slots,
            index: BTreeMap::new(),
            lru_head: None,
            lru_tail: None,
            used_bytes: 0,
            live_entries: 0,
            manifests: BTreeMap::new(),
            reference: ReferenceShard::new(),
        }
    }

    fn unlink(&mut self, idx: usize) {
        let prev = self.slots[idx].prev;
        let next = self.slots[idx].next;
        match prev {
            Some(p) => self.slots[p].next = next,
            None => self.lru_head = next,
        }
        match next {
            Some(n) => self.slots[n].prev = prev,
            None => self.lru_tail = prev,
        }
        self.slots[idx].prev = None;
        self.slots[idx].next = None;
    }

    fn push_head(&mut self, idx: usize) {
        self.slots[idx].prev = None;
        self.slots[idx].next = self.lru_head;
        match self.lru_head {
            Some(old_head) => self.slots[old_head].prev = Some(idx),
            None => self.lru_tail = Some(idx),
        }
        self.lru_head = Some(idx);
    }

    fn touch(&mut self, idx: usize) {
        if self.lru_head == Some(idx) {
            return;
        }
        self.unlink(idx);
        self.push_head(idx);
    }

    fn evict_slot(&mut self, idx: usize) -> Digest {
        assert!(self.slots[idx].occupied, "evicting unoccupied slot");
        self.unlink(idx);
        let key = self.slots[idx].key;
        let len = self.slots[idx].payload.len() as u64;
        self.index.remove(&key);
        self.slots[idx].occupied = false;
        self.slots[idx].payload.clear();
        self.slots[idx].pinned = 0;
        self.free_slots.push(idx);
        self.live_entries -= 1;
        if armed(Canary::CasByteAccountingDrift) {
            self.used_bytes = self.used_bytes.saturating_sub(len.saturating_sub(1));
        } else {
            self.used_bytes -= len;
        }
        for ring in self.manifests.values_mut() {
            ring.retain(|entry| entry.blob_key != key);
        }
        self.manifests.retain(|_, ring| !ring.is_empty());
        if !armed(Canary::CasEvictsPinnedEntry) || self.reference.pins.get(&key).copied().unwrap_or(0) == 0 {
            self.reference.remove_blob(&key);
        }
        key
    }

    fn find_eviction_victim(&self) -> Option<usize> {
        let mut cursor = self.lru_tail;
        while let Some(idx) = cursor {
            if armed(Canary::CasEvictsPinnedEntry) || self.slots[idx].pinned == 0 {
                return Some(idx);
            }
            cursor = self.slots[idx].prev;
        }
        None
    }

    fn gc_to_budget(&mut self) -> Vec<Digest> {
        let mut evicted = Vec::new();
        while self.used_bytes > self.max_bytes {
            let Some(victim) = self.find_eviction_victim() else {
                break;
            };
            evicted.push(self.evict_slot(victim));
        }
        evicted
    }

    fn put_blob(&mut self, key: Digest, payload: Vec<u8>) -> Result<Vec<Digest>, Refusal> {
        let checksum = digest(&payload);
        if checksum != key {
            return Err(Refusal::Corrupted);
        }
        if payload.len() as u64 > self.max_bytes {
            return Err(Refusal::CapacityExceeded);
        }
        if let Some(&idx) = self.index.get(&key) {
            let old_len = self.slots[idx].payload.len() as u64;
            self.slots[idx].payload = payload.clone();
            self.slots[idx].checksum = checksum;
            self.used_bytes = self.used_bytes - old_len + payload.len() as u64;
            self.touch(idx);
            self.reference.put_blob(key, payload);
            return Ok(self.gc_to_budget());
        }
        if self.free_slots.is_empty() {
            let Some(victim) = self.find_eviction_victim() else {
                return Err(Refusal::Full);
            };
            let _ = self.evict_slot(victim);
        }
        let idx = self.free_slots.pop().expect("free slot available");
        let len = payload.len() as u64;
        self.slots[idx] = Slot {
            key,
            payload: payload.clone(),
            checksum,
            pinned: 0,
            prev: None,
            next: None,
            occupied: true,
        };
        self.index.insert(key, idx);
        self.push_head(idx);
        self.used_bytes += len;
        self.live_entries += 1;
        self.reference.put_blob(key, payload);
        Ok(self.gc_to_budget())
    }

    fn get_blob(&mut self, key: &Digest) -> Option<&[u8]> {
        let &idx = self.index.get(key)?;
        self.touch(idx);
        Some(&self.slots[idx].payload)
    }

    fn pin_blob(&mut self, key: &Digest) -> bool {
        let Some(&idx) = self.index.get(key) else {
            return false;
        };
        self.slots[idx].pinned += 1;
        let count = self.slots[idx].pinned;
        self.reference.set_pin(*key, count);
        self.touch(idx);
        true
    }

    fn unpin_blob(&mut self, key: &Digest) {
        if let Some(&idx) = self.index.get(key) {
            if self.slots[idx].pinned > 0 {
                self.slots[idx].pinned -= 1;
            }
            let count = self.slots[idx].pinned;
            self.reference.set_pin(*key, count);
        }
    }

    fn put_manifest(&mut self, pre_key: Digest, manifest_key: Digest, blob_key: Digest, seq_id: u64) -> Result<(), Refusal> {
        if !self.index.contains_key(&blob_key) {
            return Err(Refusal::Missing);
        }
        let entry = ManifestEntry {
            manifest_key,
            blob_key,
            seq_id,
        };
        let ring = self.manifests.entry(pre_key).or_default();
        ring.retain(|existing| existing.manifest_key != manifest_key);
        if armed(Canary::CasManifestOrderWrong) {
            ring.push_back(entry.clone());
            while ring.len() > MANIFEST_RING_ENTRIES_MAX {
                ring.pop_front();
            }
        } else {
            ring.push_front(entry.clone());
            while ring.len() > MANIFEST_RING_ENTRIES_MAX {
                ring.pop_back();
            }
        }
        self.reference.put_manifest(pre_key, entry);
        Ok(())
    }

    fn unpinned_bytes(&self) -> u64 {
        let mut total = 0u64;
        for &idx in self.index.values() {
            if self.slots[idx].pinned == 0 {
                total += self.slots[idx].payload.len() as u64;
            }
        }
        total
    }

    fn pinned_bytes(&self) -> u64 {
        let mut total = 0u64;
        for &idx in self.index.values() {
            if self.slots[idx].pinned > 0 {
                total += self.slots[idx].payload.len() as u64;
            }
        }
        total
    }
}

#[derive(Clone, Debug)]
struct InflightFetch {
    leader: usize,
    waiters: Vec<usize>,
}

#[derive(Clone, Debug)]
struct Lease {
    holder: usize,
    expires_tick: u64,
    generation: u64,
    pinned_blob: Option<Digest>,
}

#[derive(Clone, Debug)]
enum QueuedOp {
    PutBlob {
        key: Digest,
        payload: Vec<u8>,
    },
    PutManifest {
        pre_key: Digest,
        manifest_key: Digest,
        blob_key: Digest,
    },
}

struct CasNode {
    name: String,
    shards: Vec<CasShard>,
    inflight: BTreeMap<Digest, InflightFetch>,
    leases: BTreeMap<Digest, Lease>,
    queue: VecDeque<QueuedOp>,
    queue_cap: usize,
    next_seq_id: u64,
    next_generation: u64,
    durable_blobs: BTreeMap<Digest, Vec<u8>>,
    durable_manifests: BTreeMap<(usize, Digest), VecDeque<ManifestEntry>>,
    refusals_full: u64,
    coalesced_fetches: u64,
    restarts: u64,
}

fn shard_index(key: &Digest) -> usize {
    usize::from(key.0[0]) & (CAS_SHARDS_COUNT - 1)
}

impl CasNode {
    fn new(name: String, max_bytes_per_shard: u64) -> Self {
        let mut shards = Vec::with_capacity(CAS_SHARDS_COUNT);
        for _ in 0..CAS_SHARDS_COUNT {
            shards.push(CasShard::new(max_bytes_per_shard));
        }
        Self {
            name,
            shards,
            inflight: BTreeMap::new(),
            leases: BTreeMap::new(),
            queue: VecDeque::with_capacity(QUEUE_SLOTS_MAX),
            queue_cap: QUEUE_SLOTS_MAX,
            next_seq_id: 1,
            next_generation: 1,
            durable_blobs: BTreeMap::new(),
            durable_manifests: BTreeMap::new(),
            refusals_full: 0,
            coalesced_fetches: 0,
            restarts: 0,
        }
    }

    fn sync_durable_shard(&mut self, sid: usize) {
        let shard = &self.shards[sid];
        let mut live_keys = BTreeSet::new();
        for (&k, &idx) in &shard.index {
            live_keys.insert(k);
            self.durable_blobs.insert(k, shard.slots[idx].payload.clone());
        }
        self.durable_blobs.retain(|k, _| shard_index(k) != sid || live_keys.contains(k));
        let mut live_pres = BTreeSet::new();
        for (pre, ring) in &shard.manifests {
            live_pres.insert(*pre);
            self.durable_manifests.insert((sid, *pre), ring.clone());
        }
        self.durable_manifests.retain(|(s, pre), _| *s != sid || live_pres.contains(pre));
    }

    fn put_blob(&mut self, key: Digest, payload: Vec<u8>) -> Result<(), Refusal> {
        let sid = shard_index(&key);
        let _evicted = self.shards[sid].put_blob(key, payload)?;
        self.sync_durable_shard(sid);
        Ok(())
    }

    fn put_manifest(&mut self, pre_key: Digest, manifest_key: Digest, blob_key: Digest) -> Result<(), Refusal> {
        let sid = shard_index(&blob_key);
        let seq_id = self.next_seq_id;
        self.next_seq_id += 1;
        self.shards[sid].put_manifest(pre_key, manifest_key, blob_key, seq_id)?;
        self.sync_durable_shard(sid);
        Ok(())
    }

    fn enqueue(&mut self, op: QueuedOp) -> Result<(), Refusal> {
        if self.queue.len() >= self.queue_cap {
            self.refusals_full += 1;
            return Err(Refusal::Full);
        }
        self.queue.push_back(op);
        Ok(())
    }

    fn drain_one(&mut self) -> Result<bool, Refusal> {
        let Some(op) = self.queue.pop_front() else {
            return Ok(false);
        };
        match op {
            QueuedOp::PutBlob { key, payload } => {
                let _ = self.put_blob(key, payload);
            }
            QueuedOp::PutManifest {
                pre_key,
                manifest_key,
                blob_key,
            } => {
                let _ = self.put_manifest(pre_key, manifest_key, blob_key);
            }
        }
        Ok(true)
    }

    fn fetch_or_coalesce(&mut self, key: Digest, agent: usize) -> FetchPlan {
        let sid = shard_index(&key);
        if self.shards[sid].get_blob(&key).is_some() {
            return FetchPlan::Hit;
        }
        if let Some(flight) = self.inflight.get_mut(&key) {
            if flight.leader != agent && !flight.waiters.contains(&agent) {
                flight.waiters.push(agent);
                self.coalesced_fetches += 1;
            }
            return FetchPlan::Coalesced;
        }
        self.inflight.insert(
            key,
            InflightFetch {
                leader: agent,
                waiters: Vec::new(),
            },
        );
        FetchPlan::Leader
    }

    fn complete_fetch(&mut self, key: Digest, payload: Vec<u8>) -> Result<(), Refusal> {
        let _ = self.inflight.remove(&key);
        self.put_blob(key, payload)
    }

    fn expire_leases(&mut self, now_tick: u64) {
        let expired_keys: Vec<Digest> = self
            .leases
            .iter()
            .filter(|(_, lease)| lease.expires_tick <= now_tick)
            .map(|(k, _)| *k)
            .collect();
        for key in expired_keys {
            if let Some(lease) = self.leases.remove(&key)
                && let Some(blob) = lease.pinned_blob
            {
                let sid = shard_index(&blob);
                self.shards[sid].unpin_blob(&blob);
            }
        }
    }

    fn claim_lease(&mut self, lease_key: Digest, agent: usize, now_tick: u64, pin_blob: Option<Digest>) -> LeaseOutcome {
        self.expire_leases(now_tick);
        if let Some(existing) = self.leases.get(&lease_key) {
            if existing.holder == agent {
                let generation = existing.generation;
                if let Some(lease) = self.leases.get_mut(&lease_key) {
                    lease.expires_tick = now_tick + LEASE_TTL_TICKS_DEFAULT;
                }
                return LeaseOutcome::Renewed(generation);
            }
            return LeaseOutcome::HeldByOther(existing.holder);
        }
        let pinned = pin_blob.filter(|blob| {
            let sid = shard_index(blob);
            self.shards[sid].pin_blob(blob)
        });
        let generation = self.next_generation;
        self.next_generation += 1;
        self.leases.insert(
            lease_key,
            Lease {
                holder: agent,
                expires_tick: now_tick + LEASE_TTL_TICKS_DEFAULT,
                generation,
                pinned_blob: pinned,
            },
        );
        LeaseOutcome::Granted(generation)
    }

    fn renew_lease(&mut self, lease_key: Digest, agent: usize, now_tick: u64) -> LeaseOutcome {
        self.expire_leases(now_tick);
        let Some(lease) = self.leases.get_mut(&lease_key) else {
            return LeaseOutcome::NotHolder;
        };
        if lease.holder != agent {
            return LeaseOutcome::NotHolder;
        }
        lease.expires_tick = now_tick + LEASE_TTL_TICKS_DEFAULT;
        LeaseOutcome::Renewed(lease.generation)
    }

    fn release_lease(&mut self, lease_key: Digest, agent: usize, now_tick: u64) -> LeaseOutcome {
        self.expire_leases(now_tick);
        let is_holder = self.leases.get(&lease_key).is_some_and(|lease| lease.holder == agent);
        if !is_holder {
            return LeaseOutcome::NotHolder;
        }
        if let Some(lease) = self.leases.remove(&lease_key)
            && let Some(blob) = lease.pinned_blob
        {
            let sid = shard_index(&blob);
            self.shards[sid].unpin_blob(&blob);
            let _ = self.shards[sid].gc_to_budget();
            self.sync_durable_shard(sid);
        }
        LeaseOutcome::Released
    }

    fn crash_and_restart(&mut self, max_bytes_per_shard: u64) -> Result<(), Refusal> {
        let saved_blobs = self.durable_blobs.clone();
        let saved_manifests = self.durable_manifests.clone();
        self.shards.clear();
        for _ in 0..CAS_SHARDS_COUNT {
            self.shards.push(CasShard::new(max_bytes_per_shard));
        }
        self.inflight.clear();
        self.leases.clear();
        self.queue.clear();
        for (key, payload) in &saved_blobs {
            if digest(payload) != *key {
                return Err(Refusal::Corrupted);
            }
            let sid = shard_index(key);
            self.shards[sid].put_blob(*key, payload.clone())?;
        }
        for ((sid, pre_key), ring) in &saved_manifests {
            for entry in ring.iter().rev() {
                if self.shards[*sid].index.contains_key(&entry.blob_key) {
                    self.shards[*sid].put_manifest(*pre_key, entry.manifest_key, entry.blob_key, entry.seq_id)?;
                }
            }
        }
        for sid in 0..CAS_SHARDS_COUNT {
            self.sync_durable_shard(sid);
        }
        self.restarts += 1;
        Ok(())
    }

    fn total_bytes(&self) -> u64 {
        self.shards.iter().map(|s| s.used_bytes).sum()
    }
}

fn violation(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn verify_shard_invariants(seed: u64, step: u64, node_name: &str, sid: usize, shard: &CasShard) -> Result<(), Violation> {
    let mut visited = BTreeSet::new();
    let mut cursor = shard.lru_head;
    let mut prev = None;
    let mut actual_bytes = 0u64;
    while let Some(idx) = cursor {
        if !visited.insert(idx) {
            return Err(violation(
                "CasLruCycle",
                seed,
                format!("step={step} node={node_name} shard={sid}: cycle in LRU list at slot {idx}"),
            ));
        }
        let slot = &shard.slots[idx];
        if !slot.occupied {
            return Err(violation(
                "CasLruUnoccupied",
                seed,
                format!("step={step} node={node_name} shard={sid}: unoccupied slot {idx} linked in LRU"),
            ));
        }
        if slot.prev != prev {
            return Err(violation(
                "CasLruLinkBroken",
                seed,
                format!(
                    "step={step} node={node_name} shard={sid}: slot {idx} prev={:?}, expected {prev:?}",
                    slot.prev
                ),
            ));
        }
        if digest(&slot.payload) != slot.key || slot.checksum != slot.key {
            return Err(violation(
                "CasBlobCorrupted",
                seed,
                format!("step={step} node={node_name} shard={sid}: checksum mismatch on slot {idx}"),
            ));
        }
        actual_bytes += slot.payload.len() as u64;
        prev = Some(idx);
        cursor = slot.next;
    }
    if prev != shard.lru_tail {
        return Err(violation(
            "CasLruTailBroken",
            seed,
            format!(
                "step={step} node={node_name} shard={sid}: tail={:?}, expected {prev:?}",
                shard.lru_tail
            ),
        ));
    }
    if visited.len() != shard.live_entries || shard.index.len() != shard.live_entries {
        return Err(violation(
            "CasEntryCountDrift",
            seed,
            format!(
                "step={step} node={node_name} shard={sid}: lru={} index={} live={}",
                visited.len(),
                shard.index.len(),
                shard.live_entries
            ),
        ));
    }
    if shard.used_bytes != actual_bytes {
        return Err(violation(
            "CasByteAccountingDrift",
            seed,
            format!(
                "step={step} node={node_name} shard={sid}: used_bytes={} != actual_bytes={actual_bytes}",
                shard.used_bytes
            ),
        ));
    }
    for (&pinned_key, &pin_count) in &shard.reference.pins {
        if pin_count > 0 && !shard.index.contains_key(&pinned_key) {
            return Err(violation(
                "CasEvictsPinnedEntry",
                seed,
                format!("step={step} node={node_name} shard={sid}: pinned blob (pins={pin_count}) was evicted"),
            ));
        }
    }
    if shard.used_bytes != shard.reference.used_bytes || shard.live_entries != shard.reference.blobs.len() {
        return Err(violation(
            "CasReferenceMismatch",
            seed,
            format!(
                "step={step} node={node_name} shard={sid}: shard=({} bytes, {} entries) != ref=({} bytes, {} entries)",
                shard.used_bytes,
                shard.live_entries,
                shard.reference.used_bytes,
                shard.reference.blobs.len()
            ),
        ));
    }
    if shard.unpinned_bytes() > 0 && shard.used_bytes > shard.max_bytes + shard.pinned_bytes() {
        return Err(violation(
            "CasBudgetExceeded",
            seed,
            format!(
                "step={step} node={node_name} shard={sid}: used_bytes={} > max_bytes={} + pinned={}",
                shard.used_bytes,
                shard.max_bytes,
                shard.pinned_bytes()
            ),
        ));
    }
    if shard.pinned_bytes() == 0 && shard.used_bytes > shard.max_bytes {
        return Err(violation(
            "CasMaxBytesExceeded",
            seed,
            format!(
                "step={step} node={node_name} shard={sid}: used_bytes={} > max_bytes={}",
                shard.used_bytes, shard.max_bytes
            ),
        ));
    }
    for (pre_key, ring) in &shard.manifests {
        if ring.len() > MANIFEST_RING_ENTRIES_MAX {
            return Err(violation(
                "CasManifestRingOverflow",
                seed,
                format!(
                    "step={step} node={node_name} shard={sid}: ring len {} > {MANIFEST_RING_ENTRIES_MAX}",
                    ring.len()
                ),
            ));
        }
        let mut seen_manifests = BTreeSet::new();
        let mut prev_seq = u64::MAX;
        for entry in ring {
            if !seen_manifests.insert(entry.manifest_key) {
                return Err(violation(
                    "CasManifestDuplicate",
                    seed,
                    format!("step={step} node={node_name} shard={sid}: duplicate manifest in ring {pre_key:?}"),
                ));
            }
            if entry.seq_id >= prev_seq {
                return Err(violation(
                    "CasManifestOrderWrong",
                    seed,
                    format!(
                        "step={step} node={node_name} shard={sid}: manifest seq_id {} not strictly less than previous {prev_seq}",
                        entry.seq_id
                    ),
                ));
            }
            prev_seq = entry.seq_id;
            if !shard.index.contains_key(&entry.blob_key) {
                return Err(violation(
                    "CasGhostManifest",
                    seed,
                    format!("step={step} node={node_name} shard={sid}: ghost manifest references missing blob"),
                ));
            }
        }
    }
    Ok(())
}

fn verify_node_invariants(seed: u64, step: u64, now_tick: u64, node: &CasNode) -> Result<(), Violation> {
    if node.shards.len() != CAS_SHARDS_COUNT {
        return Err(violation(
            "CasShardCountWrong",
            seed,
            format!("step={step} node={}: shards={} != {CAS_SHARDS_COUNT}", node.name, node.shards.len()),
        ));
    }
    if node.queue.len() > node.queue_cap {
        return Err(violation(
            "CasQueueOverflow",
            seed,
            format!(
                "step={step} node={}: queue {} > cap {}",
                node.name,
                node.queue.len(),
                node.queue_cap
            ),
        ));
    }
    let mut sum_bytes = 0u64;
    for (sid, shard) in node.shards.iter().enumerate() {
        verify_shard_invariants(seed, step, &node.name, sid, shard)?;
        sum_bytes += shard.used_bytes;
    }
    if node.total_bytes() != sum_bytes {
        return Err(violation(
            "CasTotalBytesDrift",
            seed,
            format!(
                "step={step} node={}: total_bytes={} != sum={sum_bytes}",
                node.name,
                node.total_bytes()
            ),
        ));
    }
    for (key, flight) in &node.inflight {
        let mut seen = BTreeSet::new();
        seen.insert(flight.leader);
        for &waiter in &flight.waiters {
            if !seen.insert(waiter) {
                return Err(violation(
                    "CasInflightDuplicateAgent",
                    seed,
                    format!("step={step} node={}: duplicate agent {waiter} on inflight {key:?}", node.name),
                ));
            }
        }
    }
    for (lease_key, lease) in &node.leases {
        if lease.expires_tick > now_tick && lease.generation == 0 {
            return Err(violation(
                "CasLeaseZeroGeneration",
                seed,
                format!("step={step} node={}: live lease {lease_key:?} has generation 0", node.name),
            ));
        }
        if let Some(blob) = lease.pinned_blob {
            let sid = shard_index(&blob);
            if !node.shards[sid].index.contains_key(&blob) {
                return Err(violation(
                    "CasEvictsPinnedEntry",
                    seed,
                    format!("step={step} node={}: lease-pinned blob was evicted", node.name),
                ));
            }
        }
    }
    Ok(())
}

fn check_rendezvous_membership_change(
    seed: u64,
    step: u64,
    before: &[String],
    after: &[String],
    added: Option<&str>,
    removed: Option<&str>,
    probe_keys: &[Digest],
) -> Result<(), Violation> {
    if before.is_empty() || after.is_empty() {
        return Ok(());
    }
    for key in probe_keys {
        let old_owner = &before[shard::owner(key, before)];
        let new_owner = &after[shard::owner(key, after)];
        if let Some(added_name) = added
            && new_owner != old_owner
            && new_owner != added_name
        {
            return Err(violation(
                "CasRendezvousAddDisruption",
                seed,
                format!("step={step}: adding {added_name} moved key from {old_owner} to {new_owner}"),
            ));
        }
        if let Some(removed_name) = removed
            && old_owner != removed_name
            && new_owner != old_owner
        {
            return Err(violation(
                "CasRendezvousRemoveDisruption",
                seed,
                format!("step={step}: removing {removed_name} moved key from {old_owner} to {new_owner}"),
            ));
        }
    }
    Ok(())
}

fn make_payload(prng: &mut Prng, tag: u64) -> (Digest, Vec<u8>) {
    let len = PAYLOAD_BYTES_MIN + prng.index(PAYLOAD_BYTES_MAX - PAYLOAD_BYTES_MIN + 1);
    let mut payload = Vec::with_capacity(len);
    let mut state = tag ^ prng.next_u64();
    for _ in 0..len {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        payload.push((state >> 56) as u8);
    }
    (digest(&payload), payload)
}

fn make_digest(domain: &str, id: u64, salt: u64) -> Digest {
    let mut hasher = Sha256::new();
    hasher.field(domain, &id.to_le_bytes());
    hasher.field("salt", &salt.to_le_bytes());
    hasher.finish()
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0xca50_51a2_d570_0001);
    let initial_nodes = CLUSTER_NODES_MIN + prng.index(CLUSTER_NODES_MAX - CLUSTER_NODES_MIN + 1);
    let agent_count = AGENTS_MIN + prng.index(AGENTS_MAX - AGENTS_MIN + 1);
    let steps = prng.between(STEPS_MIN, STEPS_MAX);

    let mut nodes: Vec<CasNode> = Vec::with_capacity(CLUSTER_NODES_MAX + 2);
    let mut active_indices: Vec<usize> = Vec::with_capacity(CLUSTER_NODES_MAX + 2);
    for idx in 0..initial_nodes {
        nodes.push(CasNode::new(format!("https://cas-{idx}.internal"), SHARD_BYTES_MAX_DEFAULT));
        active_indices.push(idx);
    }
    let mut next_node_id = initial_nodes;

    let mut pre_keys: Vec<Digest> = Vec::with_capacity(PRE_KEYS_MAX);
    for idx in 0..PRE_KEYS_MAX {
        pre_keys.push(make_digest("cas-pre-key", idx as u64, seed));
    }

    let mut blob_pool: Vec<(Digest, Vec<u8>)> = Vec::with_capacity(BLOB_POOL_MAX);
    for idx in 0..BLOB_POOL_MAX {
        let mut key_and_payload = make_payload(&mut prng, idx as u64);
        if idx < 16 {
            while shard_index(&key_and_payload.0) != 0 {
                key_and_payload = make_payload(&mut prng, idx as u64 + 1000);
            }
        }
        blob_pool.push(key_and_payload);
    }

    let probe_keys: Vec<Digest> = blob_pool.iter().map(|(k, _)| *k).collect();
    let mut lease_keys: Vec<Digest> = Vec::with_capacity(PRE_KEYS_MAX);
    for idx in 0..PRE_KEYS_MAX {
        lease_keys.push(make_digest("cas-lease", idx as u64, seed));
    }

    let mut crashed_agents: BTreeSet<usize> = BTreeSet::new();
    let mut partitions: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut manifest_counter = 0u64;
    let mut now_tick = 1u64;
    let mut saw_refusal_full = false;
    let mut saw_coalesced = false;

    {
        let (pinned_key, pinned_payload) = blob_pool[0].clone();
        nodes[0]
            .put_blob(pinned_key, pinned_payload)
            .map_err(|err| violation("CasWarmupPut", seed, format!("{err:?}")))?;
        let _ = nodes[0].claim_lease(lease_keys[0], 0, now_tick, Some(pinned_key));
        for round in 0..3u64 {
            manifest_counter += 1;
            let mkey = make_digest("cas-manifest", manifest_counter, seed ^ round);
            nodes[0]
                .put_manifest(pre_keys[0], mkey, pinned_key)
                .map_err(|err| violation("CasWarmupManifest", seed, format!("{err:?}")))?;
            verify_node_invariants(seed, 0, now_tick, &nodes[0])?;
        }
        for (evict_key, evict_payload) in blob_pool.iter().skip(1).take(10) {
            let _ = nodes[0].put_blob(*evict_key, evict_payload.clone());
            verify_node_invariants(seed, 0, now_tick, &nodes[0])?;
        }
        let _ = nodes[0].release_lease(lease_keys[0], 0, now_tick);
        verify_node_invariants(seed, 0, now_tick, &nodes[0])?;
    }

    for step in 1..=steps {
        now_tick += 1;
        let active_names: Vec<String> = active_indices.iter().map(|&idx| nodes[idx].name.clone()).collect();
        let agent = prng.index(agent_count);

        let op = match step {
            1..=10 => 0,
            11..=15 => 1,
            16..=19 => 4,
            20..=27 => 2,
            28..=31 => 3,
            _ => prng.below(12),
        };

        match op {
            0 => {
                let (key, payload) = blob_pool[prng.index(blob_pool.len())].clone();
                let target_pos = shard::owner(&key, &active_names);
                let node_idx = active_indices[target_pos];
                let res = if partitions.contains(&(agent, node_idx)) {
                    Err(Refusal::Partitioned)
                } else {
                    nodes[node_idx].put_blob(key, payload)
                };
                if partitions.contains(&(agent, node_idx)) && res != Err(Refusal::Partitioned) {
                    return Err(violation(
                        "CasPartitionBypassed",
                        seed,
                        format!("step={step}: expected Partitioned"),
                    ));
                }
            }
            1 => {
                let pre_key = pre_keys[prng.index(pre_keys.len())];
                let (blob_key, _) = blob_pool[prng.index(16)].clone();
                let target_pos = shard::owner(&blob_key, &active_names);
                let node_idx = active_indices[target_pos];
                if !partitions.contains(&(agent, node_idx)) {
                    manifest_counter += 1;
                    let mkey = make_digest("cas-manifest", manifest_counter, seed);
                    let _ = nodes[node_idx].put_manifest(pre_key, mkey, blob_key);
                }
            }
            2 => {
                let (key, payload) = blob_pool[prng.index(blob_pool.len())].clone();
                let target_pos = shard::owner(&key, &active_names);
                let node_idx = active_indices[target_pos];
                if !partitions.contains(&(agent, node_idx)) {
                    let queued_op = if prng.chance(300) {
                        manifest_counter += 1;
                        let pre_key = pre_keys[prng.index(pre_keys.len())];
                        let manifest_key = make_digest("cas-manifest-q", manifest_counter, seed);
                        QueuedOp::PutManifest {
                            pre_key,
                            manifest_key,
                            blob_key: key,
                        }
                    } else {
                        QueuedOp::PutBlob { key, payload }
                    };
                    let res = nodes[node_idx].enqueue(queued_op);
                    if res == Err(Refusal::Full) {
                        saw_refusal_full = true;
                    }
                }
            }
            3 => {
                let node_idx = active_indices[prng.index(active_indices.len())];
                let _ = nodes[node_idx].drain_one();
            }
            4 => {
                let (key, payload) = blob_pool[16 + prng.index(blob_pool.len() - 16)].clone();
                let target_pos = shard::owner(&key, &active_names);
                let node_idx = active_indices[target_pos];
                if !partitions.contains(&(agent, node_idx)) {
                    let plan1 = nodes[node_idx].fetch_or_coalesce(key, agent);
                    let other_agent = (agent + 1) % agent_count;
                    let plan2 = nodes[node_idx].fetch_or_coalesce(key, other_agent);
                    if plan1 == FetchPlan::Leader && plan2 == FetchPlan::Coalesced {
                        saw_coalesced = true;
                    }
                    if prng.chance(600) {
                        let _ = nodes[node_idx].complete_fetch(key, payload);
                    }
                }
            }
            5 => {
                let lkey = lease_keys[prng.index(lease_keys.len())];
                let (pin_blob, _) = blob_pool[prng.index(16)].clone();
                let target_pos = shard::owner(&pin_blob, &active_names);
                let node_idx = active_indices[target_pos];
                if !crashed_agents.contains(&agent) && !partitions.contains(&(agent, node_idx)) {
                    let _ = nodes[node_idx].claim_lease(lkey, agent, now_tick, Some(pin_blob));
                }
            }
            6 => {
                let lkey = lease_keys[prng.index(lease_keys.len())];
                let node_idx = active_indices[prng.index(active_indices.len())];
                if !crashed_agents.contains(&agent) && !partitions.contains(&(agent, node_idx)) {
                    let _ = nodes[node_idx].renew_lease(lkey, agent, now_tick);
                }
            }
            7 => {
                let lkey = lease_keys[prng.index(lease_keys.len())];
                let node_idx = active_indices[prng.index(active_indices.len())];
                if !partitions.contains(&(agent, node_idx)) {
                    let _ = nodes[node_idx].release_lease(lkey, agent, now_tick);
                }
            }
            8 => {
                if crashed_agents.contains(&agent) {
                    crashed_agents.remove(&agent);
                } else {
                    crashed_agents.insert(agent);
                    now_tick += LEASE_TTL_TICKS_DEFAULT + 1;
                    for &idx in &active_indices {
                        nodes[idx].expire_leases(now_tick);
                    }
                }
            }
            9 => {
                let node_idx = active_indices[prng.index(active_indices.len())];
                let pair = (agent, node_idx);
                if partitions.contains(&pair) {
                    partitions.remove(&pair);
                } else {
                    partitions.insert(pair);
                }
            }
            10 => {
                let node_idx = active_indices[prng.index(active_indices.len())];
                nodes[node_idx]
                    .crash_and_restart(SHARD_BYTES_MAX_DEFAULT)
                    .map_err(|err| violation("CasRestartCorrupted", seed, format!("step={step}: restart failed: {err:?}")))?;
            }
            _ => {
                let can_add = active_indices.len() < CLUSTER_NODES_MAX;
                let can_remove = active_indices.len() > CLUSTER_NODES_MIN;
                if can_add && (!can_remove || prng.chance(500)) {
                    let name = format!("https://cas-{next_node_id}.internal");
                    next_node_id += 1;
                    let idx = nodes.len();
                    nodes.push(CasNode::new(name.clone(), SHARD_BYTES_MAX_DEFAULT));
                    let mut after_indices = active_indices.clone();
                    after_indices.push(idx);
                    after_indices.sort_by(|&a, &b| nodes[a].name.cmp(&nodes[b].name));
                    let after_names: Vec<String> = after_indices.iter().map(|&i| nodes[i].name.clone()).collect();
                    check_rendezvous_membership_change(seed, step, &active_names, &after_names, Some(&name), None, &probe_keys)?;
                    active_indices = after_indices;
                } else if can_remove {
                    let drop_pos = prng.index(active_indices.len());
                    let removed_idx = active_indices[drop_pos];
                    let removed_name = nodes[removed_idx].name.clone();
                    let mut after_indices = active_indices.clone();
                    after_indices.remove(drop_pos);
                    let after_names: Vec<String> = after_indices.iter().map(|&i| nodes[i].name.clone()).collect();
                    check_rendezvous_membership_change(seed, step, &active_names, &after_names, None, Some(&removed_name), &probe_keys)?;
                    active_indices = after_indices;
                }
            }
        }

        for &idx in &active_indices {
            verify_node_invariants(seed, step, now_tick, &nodes[idx])?;
        }
    }

    if !saw_refusal_full {
        let node_idx = active_indices[0];
        let (key, payload) = blob_pool[0].clone();
        while nodes[node_idx].queue.len() < nodes[node_idx].queue_cap {
            let _ = nodes[node_idx].enqueue(QueuedOp::PutBlob {
                key,
                payload: payload.clone(),
            });
        }
        let refusal = nodes[node_idx].enqueue(QueuedOp::PutBlob { key, payload });
        if refusal != Err(Refusal::Full) {
            return Err(violation(
                "CasBackpressureMissing",
                seed,
                format!("expected Err(Refusal::Full) on full queue, got {refusal:?}"),
            ));
        }
    }
    if !saw_coalesced {
        let node_idx = active_indices[0];
        let (key, _) = make_payload(&mut prng, 999_999);
        let first = nodes[node_idx].fetch_or_coalesce(key, 0);
        let second = nodes[node_idx].fetch_or_coalesce(key, 1);
        if first != FetchPlan::Leader || second != FetchPlan::Coalesced {
            return Err(violation(
                "CasInflightCoalesceMissing",
                seed,
                format!("expected (Leader, Coalesced), got ({first:?}, {second:?})"),
            ));
        }
    }

    let core_steps = check_core_hot_cache_and_keepalive(seed, &mut prng, &blob_pool, &pre_keys)?;
    let lz4_steps = check_lz4_codec(seed, &mut prng)?;
    stats.keys += steps + core_steps + lz4_steps;
    Ok(())
}

const POOL_IDLE_CAP_MAX: usize = 8;
const POOL_IDLE_TTL_TICKS: u64 = 10;
const REACTOR_SLOTS_MAX: usize = 16;
const PIPELINE_BURST_MAX: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SimConn {
    id: u64,
    server_gen: u64,
    idle_since_tick: u64,
    requests_served: u64,
}

struct KeepAlivePoolSim {
    server_gen: u64,
    next_conn_id: u64,
    reactor_open: BTreeSet<u64>,
    idle_pool: Vec<SimConn>,
    total_connects: u64,
    total_reuses: u64,
    total_reconnects: u64,
    total_pipelined: u64,
}

impl KeepAlivePoolSim {
    fn new() -> Self {
        Self {
            server_gen: 1,
            next_conn_id: 1,
            reactor_open: BTreeSet::new(),
            idle_pool: Vec::new(),
            total_connects: 0,
            total_reuses: 0,
            total_reconnects: 0,
            total_pipelined: 0,
        }
    }

    fn open_fresh(&mut self, now_tick: u64) -> Result<SimConn, Refusal> {
        if self.reactor_open.len() >= REACTOR_SLOTS_MAX {
            return Err(Refusal::Full);
        }
        let id = self.next_conn_id;
        self.next_conn_id += 1;
        self.reactor_open.insert(id);
        self.total_connects += 1;
        Ok(SimConn {
            id,
            server_gen: self.server_gen,
            idle_since_tick: now_tick,
            requests_served: 0,
        })
    }

    fn close_conn(&mut self, conn: SimConn) {
        if conn.server_gen == self.server_gen {
            self.reactor_open.remove(&conn.id);
        }
    }

    fn take_pooled(&mut self, now_tick: u64) -> Option<SimConn> {
        while let Some(conn) = self.idle_pool.pop() {
            if armed(Canary::CasKeepAliveStaleReuse) || now_tick.saturating_sub(conn.idle_since_tick) < POOL_IDLE_TTL_TICKS {
                return Some(conn);
            }
            self.close_conn(conn);
        }
        None
    }

    fn put_pooled(&mut self, mut conn: SimConn, now_tick: u64) {
        conn.idle_since_tick = now_tick;
        if armed(Canary::CasKeepAlivePoolOverflow) || self.idle_pool.len() < POOL_IDLE_CAP_MAX {
            self.idle_pool.push(conn);
        } else {
            self.close_conn(conn);
        }
    }

    fn exchange_concurrent_burst(&mut self, now_tick: u64, concurrency: usize, seed: u64, step: u64) -> Result<(), Violation> {
        let mut active = Vec::with_capacity(concurrency);
        for _ in 0..concurrency {
            let conn = if let Some(pooled) = self.take_pooled(now_tick) {
                if now_tick.saturating_sub(pooled.idle_since_tick) >= POOL_IDLE_TTL_TICKS {
                    return Err(violation(
                        "CasKeepAliveStaleReuse",
                        seed,
                        format!("step={step}: reused expired idle connection in concurrent burst"),
                    ));
                }
                if pooled.server_gen == self.server_gen && self.reactor_open.contains(&pooled.id) {
                    self.total_reuses += 1;
                    pooled
                } else {
                    self.close_conn(pooled);
                    self.total_reconnects += 1;
                    match self.open_fresh(now_tick) {
                        Ok(fresh) => fresh,
                        Err(Refusal::Full) => break,
                        Err(other) => return Err(violation("CasKeepAliveConnect", seed, format!("{other:?}"))),
                    }
                }
            } else {
                match self.open_fresh(now_tick) {
                    Ok(fresh) => fresh,
                    Err(Refusal::Full) => break,
                    Err(other) => return Err(violation("CasKeepAliveConnect", seed, format!("{other:?}"))),
                }
            };
            active.push(conn);
        }
        for mut conn in active {
            conn.requests_served += 1;
            self.put_pooled(conn, now_tick);
        }
        Ok(())
    }

    fn exchange_burst(
        &mut self,
        now_tick: u64,
        burst_len: usize,
        inject_reset: bool,
        client_close: bool,
        seed: u64,
        step: u64,
    ) -> Result<(), Violation> {
        let burst = burst_len.clamp(1, PIPELINE_BURST_MAX);
        let mut conn = if let Some(pooled) = self.take_pooled(now_tick) {
            if now_tick.saturating_sub(pooled.idle_since_tick) >= POOL_IDLE_TTL_TICKS {
                return Err(violation(
                    "CasKeepAliveStaleReuse",
                    seed,
                    format!("step={step}: reused expired idle connection"),
                ));
            }
            let alive = pooled.server_gen == self.server_gen && self.reactor_open.contains(&pooled.id) && !inject_reset;
            if alive {
                self.total_reuses += 1;
                pooled
            } else {
                self.close_conn(pooled);
                self.total_reconnects += 1;
                match self.open_fresh(now_tick) {
                    Ok(fresh) => fresh,
                    Err(Refusal::Full) => return Ok(()),
                    Err(other) => return Err(violation("CasKeepAliveConnect", seed, format!("{other:?}"))),
                }
            }
        } else {
            match self.open_fresh(now_tick) {
                Ok(fresh) => fresh,
                Err(Refusal::Full) => return Ok(()),
                Err(other) => return Err(violation("CasKeepAliveConnect", seed, format!("{other:?}"))),
            }
        };

        let mut req_ids = Vec::with_capacity(burst);
        let mut resp_ids = Vec::with_capacity(burst);
        for offset in 0..burst {
            let req_id = step.saturating_mul(100).saturating_add(offset as u64);
            req_ids.push(req_id);
        }
        for &req_id in &req_ids {
            conn.requests_served += 1;
            resp_ids.push(req_id);
        }
        if resp_ids != req_ids {
            return Err(violation(
                "CasPipelineOrderBroken",
                seed,
                format!("step={step}: pipeline response order mismatch"),
            ));
        }
        if burst > 1 {
            self.total_pipelined += burst as u64;
        }
        if client_close {
            self.close_conn(conn);
        } else {
            self.put_pooled(conn, now_tick);
        }
        Ok(())
    }

    fn reap_server_idle(&mut self, now_tick: u64) {
        let mut kept = Vec::with_capacity(self.idle_pool.len());
        for conn in self.idle_pool.drain(..) {
            if conn.server_gen == self.server_gen && now_tick.saturating_sub(conn.idle_since_tick) >= POOL_IDLE_TTL_TICKS {
                self.reactor_open.remove(&conn.id);
            } else {
                kept.push(conn);
            }
        }
        self.idle_pool = kept;
    }

    fn restart_server(&mut self) {
        self.server_gen += 1;
        self.reactor_open.clear();
    }

    fn verify(&self, seed: u64, step: u64) -> Result<(), Violation> {
        if self.idle_pool.len() > POOL_IDLE_CAP_MAX {
            return Err(violation(
                "CasKeepAlivePoolOverflow",
                seed,
                format!("step={step}: idle pool {} > cap {POOL_IDLE_CAP_MAX}", self.idle_pool.len()),
            ));
        }
        if self.reactor_open.len() > REACTOR_SLOTS_MAX {
            return Err(violation(
                "CasReactorSlotOverflow",
                seed,
                format!("step={step}: reactor open {} > cap {REACTOR_SLOTS_MAX}", self.reactor_open.len()),
            ));
        }
        let mut live_ids = BTreeSet::new();
        for conn in &self.idle_pool {
            if conn.server_gen == self.server_gen && self.reactor_open.contains(&conn.id) {
                live_ids.insert(conn.id);
            }
        }
        if live_ids.len() != self.reactor_open.len() {
            return Err(violation(
                "CasKeepAliveConnLeak",
                seed,
                format!(
                    "step={step}: reactor_open={} != pooled_live={}",
                    self.reactor_open.len(),
                    live_ids.len()
                ),
            ));
        }
        Ok(())
    }
}

fn check_core_hot_cache_and_keepalive(
    seed: u64,
    prng: &mut Prng,
    blob_pool: &[(Digest, Vec<u8>)],
    pre_keys: &[Digest],
) -> Result<u64, Violation> {
    let core_max_bytes = 64 * 1024u64;
    let hot_max_bytes = 32 * 1024u64;
    let mut core = CasCore::new(CasConfig {
        max_bytes: core_max_bytes,
        hot_cache_bytes_max: hot_max_bytes,
        manifest_slots_per_shard_max: 64,
        object_slots_per_shard_max: 128,
        hot_cache_slots_per_shard_max: 64,
        flight_slots_per_shard_max: 32,
        lease_slots_per_shard_max: 32,
        fresh_slots_per_shard_max: 32,
    });
    let mut ref_objects: BTreeMap<Object, Vec<u8>> = BTreeMap::new();
    let mut pool_sim = KeepAlivePoolSim::new();
    let mut now_tick = 1u64;
    let mut saw_hot_hit = false;
    let mut saw_hot_evict_invalidation = false;
    let steps = 160u64;

    for step in 1..=steps {
        now_tick += 1;
        let op = prng.below(10);
        match op {
            0..=2 => {
                let (key, payload) = &blob_pool[prng.index(blob_pool.len())];
                let object = Object::Blob(*key);
                let out = core.apply(CasInput::PutObject {
                    object: object.clone(),
                    size_bytes: payload.len() as u64,
                    mtime_ns: now_tick * 1_000_000,
                });
                if out.value.is_ok() {
                    ref_objects.insert(object.clone(), payload.clone());
                    for effect in &out.effects {
                        if let CasEffect::EvictObject { object: evicted, .. } = effect {
                            ref_objects.remove(evicted);
                            let probe = core.apply(CasInput::HotCacheGet { object: evicted.clone() });
                            if probe.value != Ok(CasValue::HotMiss) {
                                return Err(violation(
                                    "CasHotCacheGhostEntry",
                                    seed,
                                    format!("step={step}: evicted object still hit hot cache"),
                                ));
                            }
                            saw_hot_evict_invalidation = true;
                        }
                    }
                    let _ = core.apply(CasInput::HotCachePut {
                        object,
                        payload: Arc::from(payload.as_slice()),
                    });
                }
            }
            3..=4 => {
                let (key, payload) = &blob_pool[prng.index(blob_pool.len())];
                let object = Object::Blob(*key);
                let out = core.apply(CasInput::HotCacheGet { object: object.clone() });
                match out.value {
                    Ok(CasValue::HotHit { payload: hit }) => {
                        let Some(expected) = ref_objects.get(&object) else {
                            return Err(violation(
                                "CasHotCacheGhostEntry",
                                seed,
                                format!("step={step}: hot cache returned deleted/evicted object"),
                            ));
                        };
                        if hit.as_ref() != expected.as_slice() || digest(&hit) != *key {
                            return Err(violation(
                                "CasHotCacheCorruptPayload",
                                seed,
                                format!("step={step}: hot cache payload mismatch"),
                            ));
                        }
                        saw_hot_hit = true;
                    }
                    Ok(CasValue::HotMiss) => {
                        if ref_objects.contains_key(&object) && payload.len() <= HOT_CACHE_ENTRY_BYTES_MAX {
                            let _ = core.apply(CasInput::HotCachePut {
                                object,
                                payload: Arc::from(payload.as_slice()),
                            });
                        }
                    }
                    other => {
                        return Err(violation(
                            "CasHotCacheUnexpected",
                            seed,
                            format!("step={step}: unexpected HotCacheGet result {other:?}"),
                        ));
                    }
                }
            }
            5 => {
                let (key, _) = &blob_pool[prng.index(blob_pool.len())];
                let object = Object::Blob(*key);
                let _ = core.apply(CasInput::DeleteObject { object: object.clone() });
                ref_objects.remove(&object);
                let after = core.apply(CasInput::HotCacheGet { object });
                if after.value != Ok(CasValue::HotMiss) {
                    return Err(violation(
                        "CasHotCacheGhostEntry",
                        seed,
                        format!("step={step}: deleted object remained in hot cache"),
                    ));
                }
            }
            6 => {
                let pre_key = pre_keys[prng.index(pre_keys.len())];
                let (m_dig, m_bytes) = &blob_pool[prng.index(blob_pool.len())];
                let object = Object::Manifest(pre_key, *m_dig);
                let out = core.apply(CasInput::PutObject {
                    object: object.clone(),
                    size_bytes: m_bytes.len() as u64,
                    mtime_ns: now_tick * 1_000_000,
                });
                if out.value.is_ok() {
                    ref_objects.insert(object.clone(), m_bytes.clone());
                    for effect in &out.effects {
                        if let CasEffect::EvictObject { object: evicted, .. } = effect {
                            ref_objects.remove(evicted);
                        }
                    }
                    let _ = core.apply(CasInput::HotCachePut {
                        object,
                        payload: Arc::from(m_bytes.as_slice()),
                    });
                }
                let _ = core.apply(CasInput::SeedManifests {
                    pre_key,
                    entries: vec![CoreManifestEntry {
                        mtime_ns: now_tick * 1_000_000,
                        digest: *m_dig,
                    }],
                });
                let _ = core.apply(CasInput::LookupManifests { pre_key });
            }
            7 => {
                let (key, _) = &blob_pool[prng.index(blob_pool.len())];
                let object = Object::Blob(*key);
                let first = core.apply(CasInput::FlightPlan {
                    object: object.clone(),
                    local: false,
                });
                if first.value == Ok(CasValue::FlightDecision(FlightStep::Fetch)) {
                    let _ = core.apply(CasInput::FlightPlan {
                        object: object.clone(),
                        local: false,
                    });
                    let _ = core.apply(CasInput::FlightFinish { object });
                }
            }
            8 => {
                let key = pre_keys[prng.index(pre_keys.len())];
                let holder = (prng.index(4) + 1) as u128;
                let _ = core.apply(CasInput::LeaseDecide {
                    key,
                    ask: Ask {
                        verb: Verb::Claim,
                        holder,
                        ttl_ms: 5000,
                    },
                    now_ms: now_tick * 500,
                });
                let _ = core.apply(CasInput::FreshMark {
                    pre_key: key,
                    now_ms: now_tick * 500,
                });
                let _ = core.apply(CasInput::FreshCheck {
                    pre_key: key,
                    now_ms: now_tick * 500,
                });
            }
            _ => {
                let burst = 1 + prng.index(PIPELINE_BURST_MAX);
                let inject_reset = prng.chance(150);
                let client_close = prng.chance(120);
                pool_sim.exchange_burst(now_tick, burst, inject_reset, client_close, seed, step)?;
                if prng.chance(100) {
                    now_tick += POOL_IDLE_TTL_TICKS + 1;
                    pool_sim.reap_server_idle(now_tick);
                }
                if prng.chance(80) {
                    pool_sim.restart_server();
                }
            }
        }
        if core.hot_cache_bytes() > hot_max_bytes {
            return Err(violation(
                "CasHotCacheBudgetExceeded",
                seed,
                format!("step={step}: hot_cache_bytes={} > {hot_max_bytes}", core.hot_cache_bytes()),
            ));
        }
        core.check();
        pool_sim.verify(seed, step)?;
    }

    if !saw_hot_hit {
        let (key, payload) = &blob_pool[0];
        let object = Object::Blob(*key);
        let _ = core.apply(CasInput::PutObject {
            object: object.clone(),
            size_bytes: payload.len() as u64,
            mtime_ns: now_tick * 1_000_000,
        });
        let _ = core.apply(CasInput::HotCachePut {
            object: object.clone(),
            payload: Arc::from(payload.as_slice()),
        });
        match core.apply(CasInput::HotCacheGet { object }).value {
            Ok(CasValue::HotHit { payload: hit }) if hit.as_ref() == payload.as_slice() => {}
            other => {
                return Err(violation(
                    "CasHotCacheMissAfterPut",
                    seed,
                    format!("expected HotHit after Put, got {other:?}"),
                ));
            }
        }
    }
    if !saw_hot_evict_invalidation {
        let mut tight = CasCore::new(CasConfig {
            max_bytes: 512,
            hot_cache_bytes_max: 512,
            manifest_slots_per_shard_max: 8,
            object_slots_per_shard_max: 8,
            hot_cache_slots_per_shard_max: 8,
            flight_slots_per_shard_max: 8,
            lease_slots_per_shard_max: 8,
            fresh_slots_per_shard_max: 8,
        });
        for (idx, (key, payload)) in blob_pool.iter().take(16).enumerate() {
            let object = Object::Blob(*key);
            let out = tight.apply(CasInput::PutObject {
                object: object.clone(),
                size_bytes: payload.len() as u64,
                mtime_ns: (idx as u64 + 1) * 1000,
            });
            if out.value.is_ok() {
                let _ = tight.apply(CasInput::HotCachePut {
                    object,
                    payload: Arc::from(payload.as_slice()),
                });
            }
            tight.check();
        }
    }
    pool_sim.exchange_burst(now_tick + 1, 4, false, false, seed, steps + 1)?;
    pool_sim.exchange_burst(now_tick + 2, 2, false, false, seed, steps + 2)?;
    pool_sim.verify(seed, steps + 2)?;
    pool_sim.exchange_concurrent_burst(now_tick + 3, POOL_IDLE_CAP_MAX + 4, seed, steps + 3)?;
    pool_sim.verify(seed, steps + 3)?;
    let stale_tick = now_tick + 3 + POOL_IDLE_TTL_TICKS + 2;
    pool_sim.exchange_burst(stale_tick, 2, false, false, seed, steps + 4)?;
    pool_sim.verify(seed, steps + 4)?;
    if pool_sim.total_reuses == 0 || pool_sim.total_pipelined == 0 {
        return Err(violation(
            "CasKeepAliveNotExercised",
            seed,
            format!(
                "expected keep-alive reuses and pipelining, got reuses={} pipelined={}",
                pool_sim.total_reuses, pool_sim.total_pipelined
            ),
        ));
    }
    Ok(steps)
}

fn check_lz4_codec(seed: u64, prng: &mut Prng) -> Result<u64, Violation> {
    use nanorust::lz4;
    let mut checks = 0u64;

    let mut samples: Vec<Vec<u8>> = vec![
        Vec::new(),
        vec![0x42],
        b"NRLZ".to_vec(),
        b"NRLZshort-payload".to_vec(),
        vec![0u8; 4096],
        (0..2048).map(|i| (i % 7) as u8).collect(),
        (0..10000).map(|i| ((i / 13) % 19) as u8).collect(),
    ];

    let mut elf_like = Vec::with_capacity(8192);
    elf_like.extend_from_slice(b"ELF ");
    for block in 0..32u32 {
        elf_like.extend_from_slice(&[0u8; 64]);
        for j in 0..16u32 {
            elf_like.extend_from_slice(&(block.wrapping_mul(17).wrapping_add(j)).to_le_bytes());
        }
        for _ in 0..16 {
            elf_like.extend_from_slice(&prng.next_u64().to_le_bytes());
        }
    }
    samples.push(elf_like);

    let mut random_incompressible = Vec::with_capacity(2048);
    for _ in 0..256 {
        random_incompressible.extend_from_slice(&prng.next_u64().to_le_bytes());
    }
    samples.push(random_incompressible.clone());

    for (idx, sample) in samples.iter().enumerate() {
        let compressed = lz4::compress_block(sample);
        let compressed_again = lz4::compress_block(sample);
        if compressed != compressed_again {
            return Err(violation(
                "StoreLz4Nondeterministic",
                seed,
                format!("sample {idx}: compress_block was not deterministic"),
            ));
        }
        let decoded = lz4::decompress_block(&compressed, sample.len())
            .map_err(|err| violation("StoreLz4Roundtrip", seed, format!("sample {idx}: block decode failed: {err}")))?;
        if decoded != *sample {
            return Err(violation("StoreLz4Roundtrip", seed, format!("sample {idx}: block mismatch")));
        }

        let framed = lz4::maybe_compress_with_enabled(sample, true);
        let restored = lz4::maybe_decompress(&framed)
            .map_err(|err| violation("StoreLz4FrameRoundtrip", seed, format!("sample {idx}: frame decode failed: {err}")))?;
        if restored.as_ref() != sample.as_slice() {
            return Err(violation("StoreLz4FrameRoundtrip", seed, format!("sample {idx}: frame mismatch")));
        }
        checks += 1;
    }

    let bypassed = lz4::maybe_compress_with_enabled(&random_incompressible, true);
    if !lz4::is_frame(&random_incompressible) && lz4::is_frame(&bypassed) {
        let ratio = (bypassed.len() as u64).saturating_mul(100) / (random_incompressible.len() as u64);
        if ratio >= 92 {
            return Err(violation(
                "StoreLz4BypassViolated",
                seed,
                format!("incompressible payload was framed at {ratio}%"),
            ));
        }
    }

    let structured = &samples[5];
    let valid_frame = lz4::compress_frame(structured);

    let mut inflated_len = valid_frame.clone();
    let bad_hi = (structured.len() as u64 + 1).to_le_bytes();
    inflated_len[4..12].copy_from_slice(&bad_hi);
    if lz4::decompress_frame(&inflated_len).is_ok() {
        return Err(violation(
            "StoreLz4CorruptLength",
            seed,
            "accepted frame with inflated uncompressed_len".to_string(),
        ));
    }

    let mut deflated_len = valid_frame.clone();
    let bad_lo = (structured.len() as u64 - 1).to_le_bytes();
    deflated_len[4..12].copy_from_slice(&bad_lo);
    if lz4::decompress_frame(&deflated_len).is_ok() {
        return Err(violation(
            "StoreLz4CorruptLength",
            seed,
            "accepted frame with deflated uncompressed_len".to_string(),
        ));
    }

    let mut huge_len = valid_frame.clone();
    huge_len[4..12].copy_from_slice(&u64::MAX.to_le_bytes());
    if lz4::decompress_frame(&huge_len).is_ok() {
        return Err(violation(
            "StoreLz4CorruptLength",
            seed,
            "accepted frame with u64::MAX uncompressed_len".to_string(),
        ));
    }

    let mut bomb = valid_frame.clone();
    bomb[4..12].copy_from_slice(&(256u64 * 1024 * 1024).to_le_bytes());
    if lz4::decompress_frame(&bomb).is_ok() {
        return Err(violation(
            "StoreLz4CorruptLength",
            seed,
            "accepted frame with decompression-bomb length".to_string(),
        ));
    }

    if valid_frame.len() > lz4::FRAME_HEADER_BYTES + 2 {
        let trunc = &valid_frame[..valid_frame.len() - 2];
        if lz4::decompress_frame(trunc).is_ok() {
            return Err(violation(
                "StoreLz4TruncatedAccepted",
                seed,
                "accepted truncated LZ4 frame".to_string(),
            ));
        }
    }

    let zero_offset_frame = {
        let mut f = Vec::new();
        f.extend_from_slice(&lz4::FRAME_MAGIC);
        f.extend_from_slice(&8u64.to_le_bytes());
        f.extend_from_slice(&[0x40, b'a', b'b', b'c', b'd', 0x00, 0x00]);
        f
    };
    if lz4::decompress_frame(&zero_offset_frame).is_ok() {
        return Err(violation(
            "StoreLz4ZeroOffsetAccepted",
            seed,
            "accepted LZ4 frame with zero match offset".to_string(),
        ));
    }

    for _ in 0..16 {
        let mut mutated = valid_frame.clone();
        let cut = prng.index(mutated.len());
        if prng.chance(500) {
            mutated.truncate(cut);
        } else {
            mutated[cut] ^= (1 + prng.index(255)) as u8;
        }
        if let Ok(decoded) = lz4::decompress_frame(&mutated) {
            let Ok(declared) = lz4::peek_uncompressed_len(&mutated) else {
                return Err(violation(
                    "StoreLz4CorruptHeaderAccepted",
                    seed,
                    "decoded frame whose header fails peek".to_string(),
                ));
            };
            if decoded.len() as u64 != declared {
                return Err(violation(
                    "StoreLz4CorruptLength",
                    seed,
                    format!("decoded {} bytes != declared {declared}", decoded.len()),
                ));
            }
        }
        checks += 1;
    }

    Ok(checks)
}
