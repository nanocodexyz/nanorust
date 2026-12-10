use crate::sha256::Digest;
use nanorust_index::DenseBitSet;
use nanorust_sim_core::{Canary, armed};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Duration;

pub const BLOB_GRACE: Duration = Duration::from_secs(600);
pub const INCREMENTAL_AGE_MAX: Duration = Duration::from_secs(3 * 24 * 3600);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Action,
    Incremental,
}

#[derive(Clone, Debug)]
pub struct Entry {
    pub kind: Kind,
    pub key: Digest,
    pub age: Duration,
    pub blobs: Vec<Digest>,
}

#[derive(Clone, Copy, Debug)]
pub struct Blob {
    pub bytes: u64,
    pub age: Duration,
}

#[derive(Clone, Debug, Default)]
pub struct Plan {
    pub expired: Vec<usize>,
    pub evicted: Vec<usize>,
    pub live_bytes: u64,
}

pub fn expired(entry: &Entry) -> bool {
    entry.kind == Kind::Incremental && entry.age >= INCREMENTAL_AGE_MAX
}

fn references(entry: &Entry) -> &[Digest] {
    if entry.kind == Kind::Incremental && armed(Canary::GcIgnoresIncremental) {
        return &[];
    }
    &entry.blobs
}

pub fn oldest_first(entries: &[Entry]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..entries.len()).collect();
    order.sort_by(|left, right| {
        entries[*right]
            .age
            .cmp(&entries[*left].age)
            .then(entries[*left].key.cmp(&entries[*right].key))
            .then(left.cmp(right))
    });
    order
}

pub fn entries_to_remove(entries: &[Entry], blobs: &BTreeMap<Digest, Blob>, limit_bytes: u64) -> Plan {
    let mut plan = Plan::default();
    let mut counts: BTreeMap<Digest, u64> = BTreeMap::new();
    for (index, entry) in entries.iter().enumerate() {
        if expired(entry) {
            plan.expired.push(index);
            continue;
        }
        for digest in references(entry).iter().collect::<BTreeSet<&Digest>>() {
            *counts.entry(*digest).or_default() += 1;
        }
    }
    let size = |digest: &Digest| blobs.get(digest).map_or(0, |blob| blob.bytes);
    plan.live_bytes = counts.keys().map(size).sum();
    for index in oldest_first(entries) {
        if plan.live_bytes <= limit_bytes {
            break;
        }
        if expired(&entries[index]) {
            continue;
        }
        plan.evicted.push(index);
        for digest in references(&entries[index]).iter().collect::<BTreeSet<&Digest>>() {
            let count = counts.get_mut(digest).expect("counted reference");
            assert!(*count > 0);
            *count -= 1;
            if *count == 0 {
                plan.live_bytes -= size(digest);
            }
        }
    }
    plan
}

pub fn blobs_to_remove(entries: &[Entry], removed: &DenseBitSet<usize>, blobs: &BTreeMap<Digest, Blob>) -> Vec<Digest> {
    assert_eq!(entries.len(), removed.domain_size());
    let mut referenced: BTreeSet<Digest> = BTreeSet::new();
    for (index, entry) in entries.iter().enumerate() {
        if !removed.contains(index) {
            referenced.extend(references(entry).iter().copied());
        }
    }
    blobs
        .iter()
        .filter(|(digest, blob)| !referenced.contains(digest) && blob.age >= BLOB_GRACE)
        .map(|(digest, _)| *digest)
        .collect()
}
