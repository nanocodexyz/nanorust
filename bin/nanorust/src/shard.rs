use crate::remote::Object;
use crate::sha256::{Digest, Sha256};
use nanorust_sim_core::{Canary, armed};

pub const SHARDS_MAX: usize = 256;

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
