use crate::sha256::{Digest, Sha256};
use crate::shard;
use nanorust_sim_core::{Canary, armed};

pub const NODE_SCHEMA: &str = "nanorust-node-v1";
pub const NODE_IDENTITY_BYTES_MAX: usize = 160;
pub const NODE_STATS_LINE: &str = "node ";
pub const NODE_PROBE_MILLISECONDS_MAX: u64 = 200;
pub const NODE_LOCK_MILLISECONDS_MAX: u64 = 1_500;
pub const NODE_READY_MILLISECONDS_MAX: u64 = 1_000;
pub const NODE_POLL_MILLISECONDS_MIN: u64 = 2;
pub const NODE_POLL_MILLISECONDS_MAX: u64 = 50;
pub const NODE_ENSURE_MILLISECONDS_MAX: u64 =
    NODE_LOCK_MILLISECONDS_MAX + NODE_READY_MILLISECONDS_MAX + 3 * NODE_PROBE_MILLISECONDS_MAX + 2 * NODE_POLL_MILLISECONDS_MAX;
pub const NODE_STEPS_MAX: u32 = (2 * (NODE_LOCK_MILLISECONDS_MAX + NODE_READY_MILLISECONDS_MAX) / NODE_POLL_MILLISECONDS_MIN) as u32 + 16;
pub const NODE_BACKOFF_MILLISECONDS: u64 = 60_000;
pub const NODE_IDLE_MILLISECONDS_DEFAULT: u64 = 10 * 60 * 1000;
pub const NODE_ORPHAN_IDLE_MILLISECONDS: u64 = 5_000;
pub const NODE_EXIT_GRACE_MILLISECONDS: u64 = 2_000;
pub const NODE_SOCKET_PATH_BYTES_MAX: usize = 100;
pub const NODE_SET_HEX_CHARS: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Identity {
    pub pid: u32,
    pub stamp: Digest,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NodeError {
    TooLong(usize),
    Schema,
    Field(&'static str),
}

impl std::fmt::Display for NodeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            NodeError::TooLong(bytes) => write!(formatter, "node identity of {bytes} bytes is over {NODE_IDENTITY_BYTES_MAX}"),
            NodeError::Schema => write!(formatter, "node identity does not start with {NODE_SCHEMA}"),
            NodeError::Field(name) => write!(formatter, "node identity has no valid {name}"),
        }
    }
}

impl Identity {
    pub fn encode(&self) -> String {
        assert!(self.pid != 0);
        format!("{NODE_SCHEMA} {} {}", self.pid, self.stamp.hex())
    }

    pub fn decode(text: &str) -> Result<Identity, NodeError> {
        if text.len() > NODE_IDENTITY_BYTES_MAX {
            return Err(NodeError::TooLong(text.len()));
        }
        let mut fields = text.trim_end().split(' ');
        if fields.next() != Some(NODE_SCHEMA) {
            return Err(NodeError::Schema);
        }
        let pid = fields
            .next()
            .and_then(|field| field.parse::<u32>().ok())
            .filter(|pid| *pid != 0)
            .ok_or(NodeError::Field("pid"))?;
        let stamp = fields
            .next()
            .and_then(|field| Digest::from_hex(field).filter(|digest| digest.hex() == field))
            .ok_or(NodeError::Field("stamp"))?;
        if fields.next().is_some() {
            return Err(NodeError::Field("end"));
        }
        Ok(Identity { pid, stamp })
    }

    pub fn from_stats(body: &str) -> Option<Identity> {
        if body.trim_start().starts_with('{') {
            return crate::json::parse(body)
                .ok()
                .and_then(|value| value.get("node").and_then(crate::json::Value::text).map(str::to_string))
                .and_then(|rest| Identity::decode(&rest).ok());
        }
        body.lines()
            .find_map(|line| line.strip_prefix(NODE_STATS_LINE))
            .and_then(|rest| Identity::decode(rest).ok())
    }
}

pub fn set_id(remotes: &str, token: Option<&str>) -> Digest {
    let mut hasher = Sha256::new();
    hasher.field("schema", NODE_SCHEMA.as_bytes());
    for url in shard::parse_list(remotes) {
        hasher.field("remote", url.as_bytes());
    }
    hasher.field("token", token.unwrap_or("").as_bytes());
    hasher.finish()
}

pub fn set_name(set: &Digest) -> String {
    set.hex()[..NODE_SET_HEX_CHARS].to_string()
}

pub fn stamp(device: u64, inode: u64, bytes: u64, modified_ns: i128) -> Digest {
    let mut hasher = Sha256::new();
    hasher.field("schema", NODE_SCHEMA.as_bytes());
    hasher.field("device", &device.to_le_bytes());
    hasher.field("inode", &inode.to_le_bytes());
    hasher.field("bytes", &bytes.to_le_bytes());
    hasher.field("modified", &modified_ns.to_le_bytes());
    hasher.finish()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Probe {
    Silent,
    Answered(Identity),
}

pub fn usable(probe: &Probe, mine: &Digest) -> bool {
    match probe {
        Probe::Silent => false,
        Probe::Answered(identity) => identity.stamp == *mine || armed(Canary::NodeIgnoresStamp),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    Node,
    Direct,
}

pub fn route(probe: &Probe, mine: &Digest) -> Route {
    if usable(probe, mine) { Route::Node } else { Route::Direct }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seen {
    Start { backed_off: bool },
    Probed { probe: Probe, elapsed_ms: u64 },
    Locked,
    LockBusy,
    Waited,
    Spawned,
    SpawnFailed,
    Exited,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Probe,
    Lock,
    Wait { millis: u64 },
    Spawn,
    Use,
    Direct,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Probing,
    Locking,
    Readying,
    Done,
}

#[derive(Clone, Debug)]
pub struct Starter {
    phase: Phase,
    locked: bool,
    spawned: bool,
    lock_waited_ms: u64,
    ready_waited_ms: u64,
    spent_ms: u64,
    poll_ms: u64,
    steps: u32,
}

impl Default for Starter {
    fn default() -> Self {
        Starter::new()
    }
}

impl Starter {
    pub fn new() -> Starter {
        Starter {
            phase: Phase::Probing,
            locked: false,
            spawned: false,
            lock_waited_ms: 0,
            ready_waited_ms: 0,
            spent_ms: 0,
            poll_ms: NODE_POLL_MILLISECONDS_MIN,
            steps: 0,
        }
    }

    pub fn holds_lock(&self) -> bool {
        self.locked
    }

    pub fn spawned(&self) -> bool {
        self.spawned
    }

    pub fn spent_ms(&self) -> u64 {
        self.spent_ms
    }

    pub fn finished(&self) -> bool {
        self.phase == Phase::Done
    }

    fn poll(&mut self) -> u64 {
        let millis = self.poll_ms;
        self.poll_ms = (self.poll_ms * 2).min(NODE_POLL_MILLISECONDS_MAX);
        millis
    }

    fn give_up(&mut self) -> Step {
        self.phase = Phase::Done;
        if armed(Canary::NodeNoFallback) { Step::Use } else { Step::Direct }
    }

    fn finish(&mut self, step: Step) -> Step {
        self.phase = Phase::Done;
        step
    }

    pub fn next(&mut self, seen: Seen, mine: &Digest) -> Step {
        self.steps += 1;
        assert!(self.steps <= NODE_STEPS_MAX, "a starter decides at most {NODE_STEPS_MAX} times");
        assert!(self.phase != Phase::Done, "a finished starter decides nothing more");
        match seen {
            Seen::Start { backed_off } => {
                assert!(self.steps == 1, "a starter starts once");
                if backed_off {
                    return self.finish(Step::Direct);
                }
                Step::Probe
            }
            Seen::Probed { probe, elapsed_ms } => {
                self.spent_ms += elapsed_ms;
                if self.spawned {
                    self.ready_waited_ms += elapsed_ms;
                }
                if usable(&probe, mine) {
                    return self.finish(Step::Use);
                }
                if !self.locked && !armed(Canary::NodeStartsUnlocked) {
                    self.phase = Phase::Locking;
                    self.poll_ms = NODE_POLL_MILLISECONDS_MIN;
                    return Step::Lock;
                }
                if !self.spawned {
                    if armed(Canary::NodeRestartsNever) {
                        return self.finish(Step::Use);
                    }
                    return Step::Spawn;
                }
                self.phase = Phase::Readying;
                if self.ready_waited_ms >= NODE_READY_MILLISECONDS_MAX {
                    return self.give_up();
                }
                let millis = self.poll().min(NODE_READY_MILLISECONDS_MAX - self.ready_waited_ms);
                self.ready_waited_ms += millis;
                self.spent_ms += millis;
                Step::Wait { millis }
            }
            Seen::Locked => {
                assert!(self.phase == Phase::Locking && !self.locked, "a lock is taken once, when asked");
                self.locked = true;
                self.phase = Phase::Probing;
                Step::Probe
            }
            Seen::LockBusy => {
                assert!(
                    self.phase == Phase::Locking && !self.locked,
                    "only a starter asking for the lock finds it busy"
                );
                if self.lock_waited_ms >= NODE_LOCK_MILLISECONDS_MAX {
                    return self.give_up();
                }
                let millis = self.poll().min(NODE_LOCK_MILLISECONDS_MAX - self.lock_waited_ms);
                self.lock_waited_ms += millis;
                self.spent_ms += millis;
                Step::Wait { millis }
            }
            Seen::Waited => match self.phase {
                Phase::Locking => Step::Lock,
                Phase::Readying | Phase::Probing => Step::Probe,
                Phase::Done => unreachable!("checked above"),
            },
            Seen::Spawned => {
                assert!(!self.spawned, "a starter spawns at most once");
                self.spawned = true;
                self.phase = Phase::Readying;
                self.poll_ms = NODE_POLL_MILLISECONDS_MIN;
                let millis = self.poll();
                self.ready_waited_ms += millis;
                self.spent_ms += millis;
                Step::Wait { millis }
            }
            Seen::SpawnFailed | Seen::Exited => self.give_up(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Watch {
    Stay,
    Retire,
    Exit,
}

pub struct Activity {
    pub now_ms: u64,
    pub last_ms: u64,
    pub retired_ms: Option<u64>,
    pub open: usize,
    pub pending: usize,
    pub current: bool,
    pub bound_ms: u64,
}

pub fn watch(activity: &Activity) -> Watch {
    let forwarding = activity.pending > 0 && !armed(Canary::NodeExitDropsForwards);
    if forwarding || activity.open > 0 {
        return Watch::Stay;
    }
    match activity.retired_ms {
        Some(retired_ms) => {
            if activity.now_ms.saturating_sub(retired_ms) >= NODE_EXIT_GRACE_MILLISECONDS {
                Watch::Exit
            } else {
                Watch::Stay
            }
        }
        None => {
            let limit_ms = if activity.current {
                activity.bound_ms
            } else {
                activity.bound_ms.min(NODE_ORPHAN_IDLE_MILLISECONDS)
            };
            if activity.now_ms.saturating_sub(activity.last_ms) >= limit_ms {
                Watch::Retire
            } else {
                Watch::Stay
            }
        }
    }
}
