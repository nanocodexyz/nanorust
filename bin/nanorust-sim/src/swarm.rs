use crate::{Stats, Violation};
use nanorust::batch::{self, BatchError, Record, Slot, Status};
use nanorust::remote::Object;
use nanorust::sha256::{Digest, digest};
use nanorust::shard;
use nanorust_sim_core::{Check, Prng};
use std::collections::{BTreeMap, BTreeSet};

pub const ROUTE_KEYS: u64 = 512;
pub const ROUTE_SERVERS_MAX: u64 = 8;
pub const MONOREPO_CORE_CRATES: u64 = 4;
pub const MONOREPO_MID_CRATES: u64 = 8;
pub const MONOREPO_LEAF_PACKAGES: u64 = 24;

fn violation(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn random_digest(prng: &mut Prng) -> Digest {
    digest(&prng.next_u64().to_le_bytes())
}

fn object(prng: &mut Prng) -> Object {
    match prng.below(5) {
        0 => Object::Blob(random_digest(prng)),
        1 => Object::Action(random_digest(prng)),
        2 => Object::Manifests(random_digest(prng)),
        3 => Object::Manifest(random_digest(prng), random_digest(prng)),
        _ => Object::Incremental(random_digest(prng)),
    }
}

fn bytes(prng: &mut Prng, max: u64) -> Vec<u8> {
    (0..prng.below(max + 1)).map(|_| prng.below(256) as u8).collect()
}

fn records(prng: &mut Prng) -> Vec<Record> {
    (0..prng.between(1, 12))
        .map(|_| Record {
            object: object(prng),
            status: match prng.below(4) {
                0 => Status::Missing,
                1 => Status::Deferred,
                2 => Status::Large,
                _ => Status::Present(bytes(prng, 96)),
            },
        })
        .collect()
}

fn object_bytes(object: &Object) -> usize {
    match object {
        Object::Manifest(_, _) => 1 + 2 * 32,
        _ => 1 + 32,
    }
}

fn expect(seed: u64, what: &str, got: Result<Vec<Record>, BatchError>, want: BatchError) -> Result<(), Violation> {
    match got {
        Err(error) if error == want => Ok(()),
        other => Err(violation(
            "batch-bound",
            seed,
            format!("{what}: decoded to {other:?}, not Err({want:?})"),
        )),
    }
}

fn check_codec(seed: u64, prng: &mut Prng) -> Result<(), Violation> {
    let sent = records(prng);
    let encoded = batch::encode_records(&sent);
    match batch::decode_records(&encoded) {
        Ok(back) if back == sent => {}
        other => {
            return Err(violation("batch-round-trip", seed, format!("{sent:?} decoded to {other:?}")));
        }
    }
    let wants: Vec<Object> = sent.iter().map(|record| record.object.clone()).collect();
    match batch::decode_wants(&batch::encode_wants(&wants)) {
        Ok(back) if back == wants => {}
        other => return Err(violation("batch-round-trip", seed, format!("wants {wants:?} decoded to {other:?}"))),
    }
    if !batch::answers(&wants, &sent) {
        return Err(violation(
            "batch-answers",
            seed,
            "records do not answer their own wants".to_string(),
        ));
    }
    let cut = prng.index(encoded.len());
    if let Ok(back) = batch::decode_records(&encoded[..cut]) {
        return Err(violation(
            "batch-truncated",
            seed,
            format!("{cut} of {} bytes decoded to {} records", encoded.len(), back.len()),
        ));
    }
    let wants_encoded = batch::encode_wants(&wants);
    let cut = prng.index(wants_encoded.len());
    if let Ok(back) = batch::decode_wants(&wants_encoded[..cut]) {
        return Err(violation(
            "batch-truncated",
            seed,
            format!("{cut} of {} want bytes decoded to {} objects", wants_encoded.len(), back.len()),
        ));
    }
    let mut trailing = encoded.clone();
    trailing.push(prng.below(256) as u8);
    expect(seed, "one trailing byte", batch::decode_records(&trailing), BatchError::Trailing(1))?;
    let mut magic = encoded.clone();
    magic[prng.index(4)] ^= 1 + prng.below(255) as u8;
    expect(seed, "mangled magic", batch::decode_records(&magic), BatchError::Magic)?;
    let mut kind = encoded.clone();
    let tag = prng.between(5, 255) as u8;
    kind[8] = tag;
    expect(seed, "unknown kind", batch::decode_records(&kind), BatchError::Kind(tag))?;
    let mut status = encoded.clone();
    let tag = prng.between(4, 255) as u8;
    status[8 + object_bytes(&sent[0].object)] = tag;
    expect(seed, "unknown status", batch::decode_records(&status), BatchError::Status(tag))?;
    let count = batch::BATCH_RECORDS_MAX as u64 + prng.between(1, 1 << 20);
    let mut over = batch::RECORDS_MAGIC.to_vec();
    over.extend_from_slice(&u32::try_from(count).expect("fits").to_le_bytes());
    over.extend(bytes(prng, 64));
    expect(
        seed,
        "record count over the limit",
        batch::decode_records(&over),
        BatchError::Count(count),
    )?;
    let length = batch::BATCH_INLINE_BYTES_MAX + prng.between(1, 1 << 30);
    let mut large = batch::RECORDS_MAGIC.to_vec();
    large.extend_from_slice(&1u32.to_le_bytes());
    large.push(0);
    large.extend_from_slice(&random_digest(prng).0);
    large.push(0);
    large.extend_from_slice(&length.to_le_bytes());
    large.extend(bytes(prng, 64));
    expect(
        seed,
        "inline record over the limit",
        batch::decode_records(&large),
        BatchError::RecordBytes(length),
    )?;
    Ok(())
}

fn check_plan(seed: u64, prng: &mut Prng) -> Result<(), Violation> {
    let mib = 1u64 << 20;
    let sizes: Vec<Option<u64>> = (0..prng.between(1, 64))
        .map(|_| match prng.below(6) {
            0 => None,
            1 => Some(prng.below(mib)),
            2 => Some(batch::BATCH_INLINE_BYTES_MAX + prng.below(mib)),
            3 => Some(batch::BATCH_INLINE_BYTES_MAX - prng.below(mib)),
            _ => Some(prng.below(24 * mib)),
        })
        .collect();
    let slots = batch::plan(&sizes);
    if slots.len() != sizes.len() {
        return Err(violation(
            "batch-plan",
            seed,
            format!("{} sizes, {} slots", sizes.len(), slots.len()),
        ));
    }
    let mut inline = 0u64;
    let mut first_sendable = None;
    for (index, (size, slot)) in sizes.iter().zip(&slots).enumerate() {
        let ok = match (size, slot) {
            (None, Slot::Missing) => true,
            (Some(bytes), Slot::Large) => *bytes > batch::BATCH_INLINE_BYTES_MAX,
            (Some(bytes), Slot::Inline) => {
                inline += bytes;
                *bytes <= batch::BATCH_INLINE_BYTES_MAX
            }
            (Some(bytes), Slot::Deferred) => *bytes <= batch::BATCH_INLINE_BYTES_MAX && inline + bytes > batch::BATCH_BYTES_MAX,
            _ => false,
        };
        if !ok {
            return Err(violation(
                "batch-plan",
                seed,
                format!("object {index} of {size:?} bytes got {slot:?}"),
            ));
        }
        if first_sendable.is_none() && matches!(size, Some(bytes) if *bytes <= batch::BATCH_INLINE_BYTES_MAX) {
            first_sendable = Some(index);
        }
    }
    if inline > batch::BATCH_BYTES_MAX {
        return Err(violation("batch-plan", seed, format!("{inline} inline bytes in one batch")));
    }
    if let Some(index) = first_sendable
        && slots[index] != Slot::Inline
    {
        return Err(violation("batch-plan", seed, format!("a batch made no progress: {slots:?}")));
    }
    Ok(())
}

fn check_routing(seed: u64, prng: &mut Prng) -> Result<(), Violation> {
    let count = prng.between(1, ROUTE_SERVERS_MAX) as usize;
    let mut servers: Vec<String> = Vec::new();
    while servers.len() < count {
        let name = format!("http://10.{}.{}.{}:7878", prng.below(4), prng.below(256), prng.below(256));
        if !servers.contains(&name) {
            servers.push(name);
        }
    }
    let mut shuffled = servers.clone();
    for index in (1..shuffled.len()).rev() {
        shuffled.swap(index, prng.index(index + 1));
    }
    let added = loop {
        let name = format!("http://172.16.{}.{}:7878", prng.below(256), prng.below(256));
        if !servers.contains(&name) {
            break name;
        }
    };
    let mut grown = servers.clone();
    grown.insert(prng.index(grown.len() + 1), added.clone());
    let mut load: BTreeMap<&str, u64> = BTreeMap::new();
    for _ in 0..ROUTE_KEYS {
        let key = random_digest(prng);
        let owner = shard::owner(&key, &servers);
        if owner >= servers.len() || shard::owner(&key, &servers) != owner {
            return Err(violation(
                "shard-route",
                seed,
                format!("{key} routed to {owner} of {}", servers.len()),
            ));
        }
        let name = servers[owner].as_str();
        let again = &shuffled[shard::owner(&key, &shuffled)];
        if again != name {
            return Err(violation(
                "shard-order",
                seed,
                format!("{key} routes to {name} in {servers:?} but to {again} in {shuffled:?}"),
            ));
        }
        let moved = &grown[shard::owner(&key, &grown)];
        if moved != name && *moved != added {
            return Err(violation(
                "shard-reshuffle",
                seed,
                format!("adding {added} moved {key} from {name} to {moved}"),
            ));
        }
        *load.entry(name).or_insert(0) += 1;
    }
    if count >= 2 {
        let floor = ROUTE_KEYS / (4 * count as u64);
        for server in &servers {
            let keys = load.get(server.as_str()).copied().unwrap_or(0);
            if keys < floor {
                return Err(violation(
                    "shard-spread",
                    seed,
                    format!("{server} owns {keys} of {ROUTE_KEYS} keys across {count} servers (floor {floor})"),
                ));
            }
        }
    }
    let list = shuffled.join(" , ") + ",";
    if shard::parse_list(&list) != shard::parse_list(&servers.join(",")) {
        return Err(violation("shard-list", seed, format!("{list} parses differently from {servers:?}")));
    }
    Ok(())
}

#[derive(Clone, Debug)]
struct CrateNode {
    name: String,
    content_digest: Digest,
    deps: Vec<usize>,
}

fn build_diamond_dag(prng: &mut Prng) -> Vec<CrateNode> {
    let n_core = prng.between(2, MONOREPO_CORE_CRATES) as usize;
    let n_mid = prng.between(4, MONOREPO_MID_CRATES) as usize;
    let n_leaf = prng.between(8, MONOREPO_LEAF_PACKAGES) as usize;
    let mut nodes: Vec<CrateNode> = Vec::with_capacity(n_core + n_mid + n_leaf);
    for i in 0..n_core {
        let deps: Vec<usize> = (0..i).filter(|_| prng.chance(400)).collect();
        nodes.push(CrateNode {
            name: format!("core_{i}"),
            content_digest: random_digest(prng),
            deps,
        });
    }
    for i in 0..n_mid {
        let idx = n_core + i;
        let mut deps: Vec<usize> = (0..n_core).filter(|_| prng.chance(600)).collect();
        if deps.is_empty() {
            deps.push(prng.index(n_core));
        }
        for j in 0..i {
            if prng.chance(200) {
                deps.push(n_core + j);
            }
        }
        deps.sort_unstable();
        deps.dedup();
        nodes.push(CrateNode {
            name: format!("mid_{i}"),
            content_digest: random_digest(prng),
            deps,
        });
        let _ = idx;
    }
    for i in 0..n_leaf {
        let idx = n_core + n_mid + i;
        let mut deps: Vec<usize> = Vec::new();
        for j in 0..n_mid {
            if prng.chance(300) {
                deps.push(n_core + j);
            }
        }
        if deps.is_empty() {
            deps.push(n_core + prng.index(n_mid));
        }
        for j in 0..n_core {
            if prng.chance(200) && !deps.contains(&j) {
                deps.push(j);
            }
        }
        deps.sort_unstable();
        deps.dedup();
        nodes.push(CrateNode {
            name: format!("leaf_{i}"),
            content_digest: random_digest(prng),
            deps,
        });
        let _ = idx;
    }
    nodes
}

fn crate_artifact_key(dag: &[CrateNode], idx: usize) -> Digest {
    let mut sorted_deps: Vec<usize> = dag[idx].deps.clone();
    sorted_deps.sort_unstable();
    let mut hasher = nanorust::sha256::Sha256::new();
    hasher.field("crate-name", dag[idx].name.as_bytes());
    hasher.field("content", &dag[idx].content_digest.0);
    for dep in &sorted_deps {
        let dep_key = crate_artifact_key(dag, *dep);
        hasher.field("dep", &dep_key.0);
    }
    hasher.finish()
}

fn check_monorepo_edit(seed: u64, prng: &mut Prng) -> Result<(), Violation> {
    let dag = build_diamond_dag(prng);
    let n_total = dag.len();
    let n_core_mid = dag.iter().filter(|node| !node.name.starts_with("leaf_")).count();
    let n_agents = prng.between(2, 6) as usize;
    let n_agents = n_agents.min(n_core_mid.max(1));

    let mut store: BTreeMap<Digest, Digest> = BTreeMap::new();
    let expected: BTreeMap<usize, Digest> = (0..n_total).map(|idx| (idx, crate_artifact_key(&dag, idx))).collect();
    for (&idx, &key) in &expected {
        store.insert(key, random_digest(prng));
        let _ = idx;
    }

    let mut edited_dag = dag.clone();
    let mut edit_targets: Vec<usize> = Vec::new();
    for _ in 0..n_agents {
        let target = prng.index(n_core_mid);
        if !edit_targets.contains(&target) {
            edit_targets.push(target);
            edited_dag[target].content_digest = random_digest(prng);
        }
    }
    edit_targets.sort_unstable();

    let mut invalidated: BTreeSet<usize> = BTreeSet::new();
    let mut queue: Vec<usize> = edit_targets.clone();
    while let Some(idx) = queue.pop() {
        if invalidated.insert(idx) {
            for (child_idx, node) in edited_dag.iter().enumerate() {
                if node.deps.contains(&idx) && !invalidated.contains(&child_idx) {
                    queue.push(child_idx);
                }
            }
        }
    }

    for &idx in &invalidated {
        let old_key = expected[&idx];
        store.remove(&old_key);
    }

    let new_expected: BTreeMap<usize, Digest> = (0..n_total).map(|idx| (idx, crate_artifact_key(&edited_dag, idx))).collect();

    for &idx in &invalidated {
        let new_key = new_expected[&idx];
        if store.contains_key(&new_key) {
            continue;
        }
        let all_deps_ok = edited_dag[idx].deps.iter().all(|dep| {
            let dep_key = new_expected[dep];
            store.contains_key(&dep_key)
        });
        if !all_deps_ok {
            continue;
        }
        store.insert(new_key, random_digest(prng));
    }

    for idx in 0..n_total {
        if !invalidated.contains(&idx) {
            let old_key = expected[&idx];
            let new_key = new_expected[&idx];
            if old_key != new_key {
                return Err(violation(
                    "monorepo-edit-false-invalidation",
                    seed,
                    format!("crate {} artifact key changed without being invalidated", dag[idx].name),
                ));
            }
        }
    }

    for &idx in &edit_targets {
        let new_key = new_expected[&idx];
        let old_key = expected[&idx];
        if new_key == old_key {
            return Err(violation(
                "monorepo-edit-no-change",
                seed,
                format!("edited crate {} has same artifact key", dag[idx].name),
            ));
        }
    }

    Ok(())
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x0073_7761_726d);
    check_codec(seed, &mut prng)?;
    check_plan(seed, &mut prng)?;
    check_routing(seed, &mut prng)?;
    check_monorepo_edit(seed, &mut prng)?;
    stats.keys += 4;
    Ok(())
}
