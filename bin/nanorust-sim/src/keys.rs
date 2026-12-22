use crate::{Stats, Violation};
use nanorust::retain::{self, Blob, Entry, Kind};
use nanorust::sha256::{Digest, digest};
use nanorust_index::DenseBitSet;
use nanorust_sim_core::{Check, Prng};
use std::collections::BTreeMap;
use std::time::Duration;

pub const RETAIN_BLOBS_MAX: u64 = 40;
pub const RETAIN_ENTRIES_MAX: u64 = 24;

fn violation(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn retain_violation(seed: u64, detail: String) -> Violation {
    violation("GcPlan", seed, detail)
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x6763_706c);
    let hour = 3600u64;
    let blob_count = 1 + prng.below(RETAIN_BLOBS_MAX);
    let mut blobs: BTreeMap<Digest, Blob> = BTreeMap::new();
    let mut digests: Vec<Digest> = Vec::new();
    for index in 0..blob_count {
        let digest = digest(format!("blob {seed} {index}").as_bytes());
        let age = if prng.chance(250) {
            prng.below(500)
        } else {
            600 + prng.below(10 * 24 * hour)
        };
        blobs.insert(
            digest,
            Blob {
                bytes: 1 + prng.below(1 << 20),
                age: Duration::from_secs(age),
            },
        );
        digests.push(digest);
    }
    let entry_count = 1 + prng.below(RETAIN_ENTRIES_MAX);
    let mut entries: Vec<Entry> = Vec::new();
    for index in 0..entry_count {
        let kind = if index == 0 || prng.chance(500) {
            Kind::Incremental
        } else {
            Kind::Action
        };
        let age = if index == 0 { prng.below(hour) } else { prng.below(6 * 24 * hour) };
        let mut referenced: Vec<Digest> = (0..1 + prng.below(4)).map(|_| digests[prng.index(digests.len())]).collect();
        if prng.chance(100) {
            referenced.push(digest(format!("missing {seed} {index}").as_bytes()));
        }
        entries.push(Entry {
            kind,
            key: digest(format!("entry {seed} {index}").as_bytes()),
            age: Duration::from_secs(age),
            blobs: referenced,
        });
    }
    let total: u64 = blobs.values().map(|blob| blob.bytes).sum();
    let limit = if prng.chance(300) { total } else { prng.below(total + 1) };
    let plan = retain::entries_to_remove(&entries, &blobs, limit);
    let mut removed = DenseBitSet::new_empty(entries.len());
    for index in plan.expired.iter().chain(&plan.evicted) {
        removed.set(*index, !prng.chance(50));
    }
    let doomed = retain::blobs_to_remove(&entries, &removed, &blobs);
    for (index, entry) in entries.iter().enumerate() {
        if retain::expired(entry) != plan.expired.contains(&index) {
            return Err(retain_violation(
                seed,
                format!("entry {index} ({:?}, age {:?}) expiry wrong", entry.kind, entry.age),
            ));
        }
        if removed.contains(index) {
            continue;
        }
        if let Some(lost) = entry.blobs.iter().find(|digest| doomed.contains(digest)) {
            return Err(retain_violation(
                seed,
                format!(
                    "blob {} deleted while kept {:?} entry {index} references it",
                    lost.hex(),
                    entry.kind
                ),
            ));
        }
    }
    if let Some(young) = doomed.iter().find(|digest| blobs[digest].age < retain::BLOB_GRACE) {
        return Err(retain_violation(
            seed,
            format!("blob {} deleted inside the grace period", young.hex()),
        ));
    }
    let order = retain::oldest_first(&entries);
    let rank = |index: usize| order.iter().position(|candidate| *candidate == index).expect("ranked");
    let survivors: Vec<usize> = (0..entries.len())
        .filter(|index| !plan.expired.contains(index) && !plan.evicted.contains(index))
        .collect();
    if let (Some(newest_evicted), Some(oldest_kept)) = (
        plan.evicted.iter().map(|index| rank(*index)).max(),
        survivors.iter().map(|index| rank(*index)).min(),
    ) && newest_evicted > oldest_kept
    {
        return Err(retain_violation(seed, "evicted an entry newer than one it kept".to_string()));
    }
    if plan.live_bytes > limit && !survivors.is_empty() {
        return Err(retain_violation(
            seed,
            format!("{} live bytes over the {limit} limit with entries left", plan.live_bytes),
        ));
    }
    stats.keys += entries.len() as u64;
    Ok(())
}
