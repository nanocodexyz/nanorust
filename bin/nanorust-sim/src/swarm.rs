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
pub const MONOREPO_AGENTS_MIN: u64 = 8;
pub const MONOREPO_AGENTS_MAX: u64 = 16;
pub const MONOREPO_CORE_CRATES: u64 = 4;
pub const MONOREPO_MID_CRATES: u64 = 8;
pub const MONOREPO_LEAF_PACKAGES: u64 = 24;
pub const MONOREPO_STEPS_MAX: u64 = 500_000;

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

#[derive(Clone, Debug)]
struct CrateNode {
    name: String,
    content_digest: Digest,
    deps: Vec<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AgentPhase {
    Planning,
    WaitingDep(usize),
    Compiling(usize),
    Done,
}

struct Agent {
    _id: u64,
    assigned_leaves: Vec<usize>,
    compile_order: Vec<usize>,
    at: usize,
    phase: AgentPhase,
    started_step: u64,
    total_wait_steps: u64,
    total_compile_steps: u64,
    crates_compiled: u64,
    crates_restored: u64,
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

fn topological_order(dag: &[CrateNode], targets: &[usize]) -> Vec<usize> {
    let mut needed: BTreeSet<usize> = BTreeSet::new();
    let mut stack: Vec<usize> = targets.to_vec();
    while let Some(idx) = stack.pop() {
        if needed.insert(idx) {
            stack.extend(dag[idx].deps.iter().copied());
        }
    }
    let mut order: Vec<usize> = Vec::with_capacity(needed.len());
    let mut visited: BTreeSet<usize> = BTreeSet::new();
    let mut visit_stack: Vec<(usize, bool)> = needed.iter().rev().map(|&idx| (idx, false)).collect();
    while let Some((idx, processed)) = visit_stack.pop() {
        if processed {
            if visited.insert(idx) {
                order.push(idx);
            }
            continue;
        }
        if visited.contains(&idx) {
            continue;
        }
        visit_stack.push((idx, true));
        for &dep in dag[idx].deps.iter().rev() {
            if needed.contains(&dep) && !visited.contains(&dep) {
                visit_stack.push((dep, false));
            }
        }
    }
    order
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

fn check_monorepo(seed: u64, prng: &mut Prng) -> Result<(), Violation> {
    let dag = build_diamond_dag(prng);
    let n_total = dag.len();
    let n_core_mid = dag.iter().filter(|node| !node.name.starts_with("leaf_")).count();
    let n_leaf = n_total - n_core_mid;
    let n_agents = prng.between(MONOREPO_AGENTS_MIN, MONOREPO_AGENTS_MAX.min(n_leaf as u64)) as usize;

    let leaf_indices: Vec<usize> = (n_core_mid..n_total).collect();
    let mut agents: Vec<Agent> = Vec::with_capacity(n_agents);
    for agent_id in 0..n_agents {
        let assigned: Vec<usize> = leaf_indices
            .iter()
            .copied()
            .skip(agent_id * n_leaf / n_agents)
            .take((n_leaf + n_agents - 1) / n_agents)
            .collect();
        let compile_order = topological_order(&dag, &assigned);
        agents.push(Agent {
            _id: agent_id as u64,
            assigned_leaves: assigned,
            compile_order,
            at: 0,
            phase: AgentPhase::Planning,
            started_step: 0,
            total_wait_steps: 0,
            total_compile_steps: 0,
            crates_compiled: 0,
            crates_restored: 0,
        });
    }
    if agents.iter().any(|a| a.assigned_leaves.is_empty()) {
        return Ok(());
    }

    let mut store: BTreeMap<Digest, Digest> = BTreeMap::new();
    let mut flights = Flights::default();
    let mut compiling: BTreeSet<usize> = BTreeSet::new();
    let mut compiled: BTreeSet<usize> = BTreeSet::new();
    let mut compile_counts: BTreeMap<usize, u64> = BTreeMap::new();
    let mut steps = 0u64;

    let expected_artifacts: BTreeMap<usize, Digest> = (0..n_total).map(|idx| (idx, crate_artifact_key(&dag, idx))).collect();

    loop {
        let active_count = agents.iter().filter(|a| a.phase != AgentPhase::Done).count();
        if active_count == 0 {
            break;
        }
        steps += 1;
        if steps > MONOREPO_STEPS_MAX {
            return Err(violation(
                "monorepo-stall",
                seed,
                format!("{active_count} agents still active after {steps} steps"),
            ));
        }

        let agent_idx = prng.index(agents.len());
        let agent = &mut agents[agent_idx];
        if agent.phase == AgentPhase::Done {
            continue;
        }

        match agent.phase {
            AgentPhase::Planning => {
                if agent.at >= agent.compile_order.len() {
                    agent.phase = AgentPhase::Done;
                    continue;
                }
                let crate_idx = agent.compile_order[agent.at];
                let all_deps_ready = dag[crate_idx].deps.iter().all(|dep| compiled.contains(dep));
                if !all_deps_ready {
                    agent.total_wait_steps += 1;
                    continue;
                }
                let artifact_key = expected_artifacts[&crate_idx];
                let obj = Object::Blob(artifact_key);
                let in_store = store.contains_key(&artifact_key);
                match flights.plan(&obj, in_store) {
                    Step::Local => {
                        agent.at += 1;
                        agent.crates_restored += 1;
                    }
                    Step::Wait => {
                        agent.phase = AgentPhase::WaitingDep(crate_idx);
                        agent.total_wait_steps += 1;
                    }
                    Step::Fetch => {
                        if !compiling.insert(crate_idx) {
                            return Err(violation(
                                "monorepo-double-compile",
                                seed,
                                format!("crate {} already being compiled", dag[crate_idx].name),
                            ));
                        }
                        agent.phase = AgentPhase::Compiling(crate_idx);
                        agent.started_step = steps;
                    }
                }
            }
            AgentPhase::WaitingDep(crate_idx) => {
                let artifact_key = expected_artifacts[&crate_idx];
                let obj = Object::Blob(artifact_key);
                if !flights.in_flight(&obj) {
                    agent.at += 1;
                    agent.crates_restored += 1;
                    agent.phase = AgentPhase::Planning;
                } else {
                    agent.total_wait_steps += 1;
                }
            }
            AgentPhase::Compiling(crate_idx) => {
                let compile_duration = prng.between(1, 5);
                if steps - agent.started_step >= compile_duration {
                    let artifact_key = expected_artifacts[&crate_idx];
                    let result_digest = random_digest(prng);
                    store.insert(artifact_key, result_digest);
                    compiled.insert(crate_idx);
                    compiling.remove(&crate_idx);
                    let obj = Object::Blob(artifact_key);
                    flights.finish(&obj);
                    *compile_counts.entry(crate_idx).or_insert(0) += 1;
                    agent.crates_compiled += 1;
                    agent.total_compile_steps += steps - agent.started_step;
                    agent.at += 1;
                    agent.phase = AgentPhase::Planning;
                } else {
                    agent.total_compile_steps += 1;
                }
            }
            AgentPhase::Done => {}
        }
    }

    for (&crate_idx, &count) in &compile_counts {
        if count > 1 {
            return Err(violation(
                "monorepo-duplicate-compile",
                seed,
                format!(
                    "crate {} compiled {count} times (single-flight coalescing failed)",
                    dag[crate_idx].name
                ),
            ));
        }
    }

    let shared_crates: Vec<usize> = (0..n_core_mid)
        .filter(|idx| agents.iter().filter(|a| a.compile_order.contains(idx)).count() >= 2)
        .collect();
    for &idx in &shared_crates {
        let count = compile_counts.get(&idx).copied().unwrap_or(0);
        if count > 1 {
            return Err(violation(
                "monorepo-shared-recompile",
                seed,
                format!("shared crate {} compiled {count} times across {} agents", dag[idx].name, n_agents),
            ));
        }
    }

    for idx in 0..n_total {
        if compiled.contains(&idx) || agents.iter().all(|a| !a.compile_order.contains(&idx)) {
            continue;
        }
        let artifact_key = expected_artifacts[&idx];
        if !store.contains_key(&artifact_key) {
            return Err(violation(
                "monorepo-missing-artifact",
                seed,
                format!("crate {} needed but neither compiled nor in store", dag[idx].name),
            ));
        }
    }

    let artifact_keys_first: BTreeMap<usize, Digest> = (0..n_total).map(|idx| (idx, crate_artifact_key(&dag, idx))).collect();
    for idx in 0..n_total {
        if artifact_keys_first[&idx] != expected_artifacts[&idx] {
            return Err(violation(
                "monorepo-nondeterministic",
                seed,
                format!("crate {} artifact key differs on recomputation", dag[idx].name),
            ));
        }
    }

    if !flights.is_empty() {
        return Err(violation(
            "monorepo-flight-leak",
            seed,
            format!("{} flights never landed", flights.len()),
        ));
    }

    Ok(())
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
    check_tier(seed, &mut prng)?;
    check_monorepo(seed, &mut prng)?;
    check_monorepo_edit(seed, &mut prng)?;
    stats.keys += 6;
    Ok(())
}
