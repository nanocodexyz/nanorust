use crate::remote::Object;
use crate::sha256::{Digest, Sha256};
use nanorust_sim_core::{Canary, armed};

pub const SHARDS_MAX: usize = 256;
pub const SPEED_SCORE_BASE: u64 = 1000;
pub const LOAD_CONGESTION_MILLI: u64 = 250;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkerProfile {
    pub id: String,
    pub speed_score: u32,
    pub rtt_ms: u32,
    pub active_jobs: u32,
    pub max_slots: u32,
    pub healthy: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RankedWorker {
    pub index: usize,
    pub id: String,
    pub predicted_completion_us: u64,
    pub load_factor_milli: u64,
    pub affinity_score: u64,
}

pub fn load_factor_milli(active_jobs: u32, max_slots: u32) -> u64 {
    let slots = u64::from(max_slots.max(1));
    let active = u64::from(active_jobs);
    if active < slots {
        1000u64.saturating_add(active.saturating_mul(LOAD_CONGESTION_MILLI) / slots)
    } else {
        active.saturating_add(1).saturating_mul(1000) / slots
    }
}

pub fn predicted_completion_us(worker: &WorkerProfile, estimated_work_ms: u64) -> u64 {
    let work_us = estimated_work_ms.max(1).saturating_mul(1000);
    let speed = u64::from(worker.speed_score.max(1));
    let base_exec_us = work_us.saturating_mul(SPEED_SCORE_BASE) / speed;
    let load = load_factor_milli(worker.active_jobs, worker.max_slots);
    let loaded_exec_us = base_exec_us.saturating_mul(load) / 1000;
    let rtt_us = u64::from(worker.rtt_ms).saturating_mul(1000);
    rtt_us.saturating_add(loaded_exec_us)
}

pub fn rank_workers(workers: &[WorkerProfile], estimated_work_ms: u64, affinity_key: Option<&Digest>) -> Vec<RankedWorker> {
    let mut ranked: Vec<RankedWorker> = workers
        .iter()
        .enumerate()
        .filter(|(_, worker)| worker.healthy)
        .map(|(index, worker)| RankedWorker {
            index,
            id: worker.id.clone(),
            predicted_completion_us: predicted_completion_us(worker, estimated_work_ms),
            load_factor_milli: load_factor_milli(worker.active_jobs, worker.max_slots),
            affinity_score: affinity_key.map_or(0, |key| score(&worker.id, key)),
        })
        .collect();
    ranked.sort_by(|a, b| {
        a.predicted_completion_us
            .cmp(&b.predicted_completion_us)
            .then_with(|| workers[a.index].rtt_ms.cmp(&workers[b.index].rtt_ms))
            .then_with(|| b.affinity_score.cmp(&a.affinity_score))
            .then_with(|| a.id.cmp(&b.id))
    });
    ranked
}

pub fn select_worker(workers: &[WorkerProfile], estimated_work_ms: u64, affinity_key: Option<&Digest>) -> Option<usize> {
    rank_workers(workers, estimated_work_ms, affinity_key)
        .first()
        .map(|entry| entry.index)
}

pub fn parse_list(text: &str) -> Vec<String> {
    let mut out: Vec<String> = text
        .split(',')
        .map(|url| url.trim().trim_end_matches('/').to_string())
        .filter(|url| !url.is_empty())
        .collect();
    out.sort();
    out.dedup();
    out
}

pub fn score(server: &str, key: &Digest) -> u64 {
    let mut hasher = Sha256::new();
    hasher.field("server", server.as_bytes());
    hasher.field("key", &key.0);
    let digest = hasher.finish();
    u64::from_le_bytes(digest.0[..8].try_into().expect("digest holds 8 bytes"))
}

fn score_precomputed(prefix: &Sha256, key: &Digest) -> u64 {
    let mut hasher = prefix.clone();
    hasher.field("key", &key.0);
    let digest = hasher.finish();
    u64::from_le_bytes(digest.0[..8].try_into().expect("digest holds 8 bytes"))
}

fn server_prefix(server: &str) -> Sha256 {
    let mut hasher = Sha256::new();
    hasher.field("server", server.as_bytes());
    hasher
}

pub fn owner(key: &Digest, servers: &[String]) -> usize {
    assert!(!servers.is_empty() && servers.len() <= SHARDS_MAX, "1 to {SHARDS_MAX} shards");
    if armed(Canary::RemoteShardIgnoresKey) {
        return 0;
    }
    if armed(Canary::RemoteShardByPosition) {
        return usize::from(key.0[0]) % servers.len();
    }
    let mut best = 0usize;
    let mut best_score = score(&servers[0], key);
    for (index, server) in servers.iter().enumerate().skip(1) {
        let candidate = score(server, key);
        if candidate > best_score || (candidate == best_score && *server < servers[best]) {
            best = index;
            best_score = candidate;
        }
    }
    best
}

pub fn key_of(object: &Object) -> Digest {
    match object {
        Object::Blob(key) | Object::Action(key) | Object::Manifests(key) | Object::Incremental(key) => *key,
        Object::Manifest(pre_key, _) => *pre_key,
    }
}

pub fn owners_batch(keys: &[Digest], servers: &[String]) -> Vec<usize> {
    assert!(!servers.is_empty() && servers.len() <= SHARDS_MAX, "1 to {SHARDS_MAX} shards");
    if servers.len() == 1 {
        return vec![0; keys.len()];
    }
    let prefixes: Vec<Sha256> = servers.iter().map(|s| server_prefix(s)).collect();
    let mut result = Vec::with_capacity(keys.len());
    for key in keys {
        if armed(Canary::RemoteShardIgnoresKey) {
            result.push(0);
            continue;
        }
        if armed(Canary::RemoteShardByPosition) {
            result.push(usize::from(key.0[0]) % servers.len());
            continue;
        }
        let mut best = 0usize;
        let mut best_score = score_precomputed(&prefixes[0], key);
        for (srv_idx, prefix) in prefixes.iter().enumerate().skip(1) {
            let candidate = score_precomputed(prefix, key);
            if candidate > best_score || (candidate == best_score && servers[srv_idx] < servers[best]) {
                best = srv_idx;
                best_score = candidate;
            }
        }
        result.push(best);
    }
    result
}

pub fn group_by_owner(keys: &[Digest], servers: &[String]) -> Vec<Vec<usize>> {
    let owners = owners_batch(keys, servers);
    let mut groups: Vec<Vec<usize>> = (0..servers.len()).map(|_| Vec::new()).collect();
    for (idx, owner) in owners.iter().enumerate() {
        groups[*owner].push(idx);
    }
    groups
}
