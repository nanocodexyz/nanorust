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
