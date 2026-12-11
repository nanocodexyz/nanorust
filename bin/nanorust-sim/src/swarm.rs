use crate::{Stats, Violation};
use nanorust::batch::{self, BatchError, Record, Slot, Status};
use nanorust::remote::{Object, check_upload};
use nanorust::sha256::{Digest, digest};
use nanorust::shard;
use nanorust::tier::{self, Flights, Step};
use nanorust_sim_core::{Check, Prng};
use std::collections::{BTreeMap, BTreeSet};

pub const ROUTE_KEYS: u64 = 512;
pub const ROUTE_SERVERS_MAX: u64 = 8;
pub const TIER_OBJECTS_MAX: u64 = 16;
pub const TIER_REQUESTS_MAX: u64 = 24;
pub const TIER_STEPS_MAX: u64 = 50_000;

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Upstream {
    Good,
    Corrupt,
    Absent,
}

enum Phase {
    Plan,
    Fetch(Vec<Object>, Vec<Object>, usize),
    Wait(Vec<Object>),
    Done,
}

struct Request {
    wants: Vec<Object>,
    phase: Phase,
}

fn check_tier(seed: u64, prng: &mut Prng) -> Result<(), Violation> {
    let count = prng.between(1, TIER_OBJECTS_MAX) as usize;
    let mut good: BTreeMap<Object, Vec<u8>> = BTreeMap::new();
    let mut upstream: BTreeMap<Object, Upstream> = BTreeMap::new();
    let mut local: BTreeMap<Object, Vec<u8>> = BTreeMap::new();
    let mut objects = Vec::new();
    for index in 0..count {
        let mut content = bytes(prng, 32);
        content.extend_from_slice(&(index as u64).to_le_bytes());
        let object = Object::Blob(digest(&content));
        let kind = *prng.pick(&[Upstream::Good, Upstream::Good, Upstream::Corrupt, Upstream::Absent]);
        if kind == Upstream::Good && prng.chance(200) {
            local.insert(object.clone(), content.clone());
        }
        good.insert(object.clone(), content);
        upstream.insert(object.clone(), kind);
        objects.push(object);
    }
    let mut requests: Vec<Request> = (0..prng.between(2, TIER_REQUESTS_MAX))
        .map(|_| {
            let mut wants: Vec<Object> = objects.iter().filter(|_| prng.chance(600)).cloned().collect();
            if wants.is_empty() {
                wants.push(prng.pick(&objects).clone());
            }
            Request { wants, phase: Phase::Plan }
        })
        .collect();
    let mut flights = Flights::default();
    let mut fetching: BTreeSet<Object> = BTreeSet::new();
    let mut fetched: BTreeMap<Object, u64> = BTreeMap::new();
    let mut steps = 0u64;
    loop {
        let active: Vec<usize> = (0..requests.len())
            .filter(|index| !matches!(requests[*index].phase, Phase::Done))
            .collect();
        if active.is_empty() {
            break;
        }
        steps += 1;
        if steps > TIER_STEPS_MAX {
            return Err(violation(
                "tier-stall",
                seed,
                format!("{} requests still open after {steps} steps", active.len()),
            ));
        }
        let request = &mut requests[*prng.pick(&active)];
        request.phase = match std::mem::replace(&mut request.phase, Phase::Done) {
            Phase::Plan => {
                let (mut lead, mut wait) = (Vec::new(), Vec::new());
                for object in &request.wants {
                    match flights.plan(object, local.contains_key(object)) {
                        Step::Local => {}
                        Step::Fetch => lead.push(object.clone()),
                        Step::Wait => wait.push(object.clone()),
                    }
                }
                Phase::Fetch(lead, wait, 0)
            }
            Phase::Fetch(lead, wait, at) if at < lead.len() => {
                let object = lead[at].clone();
                if !fetching.insert(object.clone()) {
                    return Err(violation(
                        "tier-duplicate-fetch",
                        seed,
                        format!("{object:?} fetched by two requests at once"),
                    ));
                }
                let sent = match upstream[&object] {
                    Upstream::Good => Some(good[&object].clone()),
                    Upstream::Corrupt => Some(bytes(prng, 32)),
                    Upstream::Absent => None,
                };
                if let Some(sent) = sent
                    && tier::admit(&object, &sent).is_ok()
                {
                    if check_upload(&object, &sent).is_err() {
                        return Err(violation("tier-stores-bad", seed, format!("{object:?} stored unchecked bytes")));
                    }
                    local.entry(object.clone()).or_insert(sent);
                }
                if upstream[&object] == Upstream::Good {
                    let times = fetched.entry(object.clone()).or_insert(0);
                    *times += 1;
                    if *times > 1 {
                        return Err(violation("tier-refetch", seed, format!("{object:?} fetched {times} times")));
                    }
                }
                Phase::Fetch(lead, wait, at + 1)
            }
            Phase::Fetch(lead, wait, _) => {
                for object in &lead {
                    fetching.remove(object);
                    flights.finish(object);
                }
                Phase::Wait(wait)
            }
            Phase::Wait(wait) if wait.iter().any(|object| flights.in_flight(object)) => Phase::Wait(wait),
            Phase::Wait(_) => {
                for object in &request.wants {
                    let answer = local.get(object);
                    let expected = (upstream[object] == Upstream::Good || answer.is_some()).then(|| &good[object]);
                    if answer.is_some_and(|bytes| check_upload(object, bytes).is_err()) || answer != expected {
                        return Err(violation(
                            "tier-answer",
                            seed,
                            format!("{object:?} ({:?} upstream) answered {answer:?}", upstream[object]),
                        ));
                    }
                }
                Phase::Done
            }
            Phase::Done => Phase::Done,
        };
    }
    if !flights.is_empty() {
        return Err(violation("tier-leak", seed, format!("{} flights never landed", flights.len())));
    }
    Ok(())
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x0073_7761_726d);
    check_codec(seed, &mut prng)?;
    check_plan(seed, &mut prng)?;
    check_routing(seed, &mut prng)?;
    check_tier(seed, &mut prng)?;
    stats.keys += 4;
    Ok(())
}
