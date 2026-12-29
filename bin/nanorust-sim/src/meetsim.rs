use crate::{Stats, Violation};
use nanorust::meet::{
    self, Answer, Ask, Finish, MEET_HOLD_MILLISECONDS_MAX, MEET_POLL_MILLISECONDS_MAX, MEET_RENEW_MILLISECONDS,
    MEET_TTL_MILLISECONDS_DEFAULT, MEET_WAIT_MILLISECONDS_MAX, Meet, Seen, Step, Table, Verb,
};
use nanorust::sha256::{Digest, Sha256};
use nanorust_sim_core::{Check, Prng};
use std::collections::{BTreeMap, BTreeSet};

pub const MACHINES_MAX: u64 = 8;
pub const TIERS_MAX: u64 = 3;
pub const KEYS_MAX: u64 = 4;
pub const VERSIONS_MAX: u64 = 3;
pub const UNITS_MIN: u64 = 6;
pub const UNITS_MAX: u64 = 48;
pub const COMPILE_MILLISECONDS_MAX: u64 = 15 * 60 * 1000;
pub const UPLOAD_MILLISECONDS_MAX: u64 = 2_000;
pub const ARRIVAL_MILLISECONDS_MAX: u64 = 60 * 60 * 1000;
pub const CLUSTER_MILLISECONDS_MAX: u64 = 2_000;
pub const IO_MILLISECONDS_MAX: u64 = 40;
pub const RENEW_DELAY_MILLISECONDS_MAX: u64 = MEET_RENEW_MILLISECONDS / 2;
pub const CLOCK_JUMPS_MAX: u64 = 4;
pub const CLOCK_JUMP_MILLISECONDS_MAX: u64 = 2 * MEET_TTL_MILLISECONDS_DEFAULT;
pub const EVENTS_MAX: u64 = 8_000_000;

const _: () = assert!(MEET_RENEW_MILLISECONDS + RENEW_DELAY_MILLISECONDS_MAX + IO_MILLISECONDS_MAX < MEET_TTL_MILLISECONDS_DEFAULT);

fn violation(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Fate {
    Store,
    Crash,
    Hang,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Meeting,
    Compiling,
    Finishing,
    Done,
    Crashed,
    Hung,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Path {
    Direct,
    Forward,
    Local(usize),
}

struct Unit {
    machine: usize,
    key: usize,
    version: u64,
    holder: u128,
    may_wait: bool,
    arrived_ms: u64,
    meet: Meet,
    pending: Step,
    state: State,
    fate: Fate,
    compile_ms: u64,
    upload_ms: u64,
    table: Option<usize>,
    holding: bool,
    finishing: Vec<Finish>,
    leased: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Event {
    Step(usize),
    Compiled(usize),
    Uploaded(usize),
    SendRenew(usize),
    DeliverRenew(usize),
    Jump(usize, u64),
}

struct World {
    seed: u64,
    prng: Prng,
    origin_old: bool,
    paths: Vec<Path>,
    tables: Vec<Table>,
    offsets: Vec<u64>,
    shadow: Vec<BTreeMap<Digest, (u128, u64)>>,
    units: Vec<Unit>,
    stored: BTreeSet<(usize, u64)>,
    queue: BTreeMap<(u64, u64), Event>,
    sequence: u64,
    events: u64,
    compiled: u64,
    coalesced: u64,
    nesting: bool,
}

fn lease_key(key: usize, version: u64) -> (Digest, Digest) {
    let mut pre = Sha256::new();
    pre.field("meet-pre-key", &(key as u64).to_le_bytes());
    let pre_key = pre.finish();
    let mut hasher = Sha256::new();
    hasher.field("meet-key", &pre_key.0);
    hasher.field("version", &version.to_le_bytes());
    (pre_key, hasher.finish())
}

impl World {
    fn schedule(&mut self, at_ms: u64, event: Event) {
        self.sequence += 1;
        self.queue.insert((at_ms, self.sequence), event);
    }

    fn io_ms(&mut self) -> u64 {
        1 + self.prng.below(IO_MILLISECONDS_MAX)
    }

    fn route(&self, machine: usize) -> Option<usize> {
        match self.paths[machine] {
            Path::Direct if self.origin_old => None,
            Path::Direct => Some(0),
            Path::Forward if self.origin_old => Some(1 + machine),
            Path::Forward => Some(0),
            Path::Local(tier) => Some(1 + MACHINES_MAX as usize + tier),
        }
    }

    fn arrive(&mut self, machine: usize, key: usize, version: u64, may_wait: bool, at_ms: u64) -> usize {
        let index = self.units.len();
        let fate = match self.prng.below(16) {
            0 => Fate::Crash,
            1 => Fate::Hang,
            _ => Fate::Store,
        };
        let compile_ms = 1 + if self.prng.chance(100) {
            self.prng.below(COMPILE_MILLISECONDS_MAX)
        } else {
            self.prng.below(30_000)
        };
        let upload_ms = 1 + self.prng.below(UPLOAD_MILLISECONDS_MAX);
        let holder = u128::from(self.prng.next_u64()) << 64 | (index as u128 + 1);
        self.units.push(Unit {
            machine,
            key,
            version,
            holder,
            may_wait,
            arrived_ms: at_ms,
            meet: Meet::new(may_wait, true, at_ms),
            pending: Step::Claim,
            state: State::Meeting,
            fate,
            compile_ms,
            upload_ms,
            table: None,
            holding: false,
            finishing: Vec::new(),
            leased: false,
        });
        self.schedule(at_ms, Event::Step(index));
        index
    }

    fn decide(&mut self, index: usize, verb: Verb, table: usize, now_ms: u64) -> Result<Answer, Violation> {
        let seed = self.seed;
        let unit = &self.units[index];
        let (pre_key, key) = lease_key(unit.key, unit.version);
        let ask = Ask {
            verb,
            holder: unit.holder,
            ttl_ms: MEET_TTL_MILLISECONDS_DEFAULT,
        };
        let wire = Ask::decode(ask.encode().as_bytes()).map_err(|error| violation("MeetWireBroken", seed, error.to_string()))?;
        let parsed = meet::parse_path(&meet::path(&pre_key, &key));
        if wire != ask || parsed != Some((pre_key, key)) {
            return Err(violation("MeetWireBroken", seed, format!("{ask:?} came back as {wire:?}")));
        }
        let server_ms = now_ms + self.offsets[table];
        let answer = self.tables[table].decide(&key, &wire, server_ms);
        if Answer::decode(answer.status(), answer.encode().as_bytes()) != Some(answer) {
            return Err(violation("MeetWireBroken", seed, format!("{answer:?} did not round trip")));
        }
        let shadow = &mut self.shadow[table];
        let live = shadow.get(&key).copied().filter(|(_, expires_ms)| *expires_ms > server_ms);
        match answer {
            Answer::Granted { ttl_ms } => {
                if wire.verb == Verb::Renew && live.is_none() {
                    return Err(violation(
                        "MeetRenewRecreatesLease",
                        seed,
                        format!("table {table} granted unit {index} a renewal without a live lease at {server_ms} ms"),
                    ));
                }
                if let Some((other, expires_ms)) = live
                    && other != wire.holder
                {
                    return Err(violation(
                        "MeetTwoLiveHolders",
                        seed,
                        format!(
                            "table {table} granted key {} version {} to unit {index} while another holder's lease runs {} ms more",
                            unit.key,
                            unit.version,
                            expires_ms - server_ms
                        ),
                    ));
                }
                shadow.insert(key, (wire.holder, server_ms + ttl_ms));
            }
            Answer::Released => {
                if live.is_some_and(|(other, _)| other == wire.holder) {
                    shadow.remove(&key);
                }
            }
            Answer::Held { .. } | Answer::Lost | Answer::Full => {}
        }
        Ok(answer)
    }

    fn claim(&mut self, index: usize, now_ms: u64) -> Result<Seen, Violation> {
        let Some(table) = self.route(self.units[index].machine) else {
            return Ok(Seen::Unavailable);
        };
        self.units[index].table = Some(table);
        Ok(match self.decide(index, Verb::Claim, table, now_ms)? {
            Answer::Granted { .. } => Seen::Granted,
            Answer::Held { retry_ms } => Seen::Held { retry_ms },
            Answer::Released | Answer::Lost | Answer::Full => Seen::Unavailable,
        })
    }

    fn visible(&self, index: usize) -> bool {
        let unit = &self.units[index];
        self.stored.contains(&(unit.key, unit.version))
    }

    fn step(&mut self, index: usize, now_ms: u64) -> Result<(), Violation> {
        let seed = self.seed;
        let seen = match self.units[index].pending {
            Step::Claim | Step::Wait { .. } => self.claim(index, now_ms)?,
            Step::Lookup if self.visible(index) => Seen::Matched,
            Step::Lookup => Seen::Missed,
            Step::Restore | Step::Compile { .. } => unreachable!("a terminal step performs nothing"),
        };
        let unit = &mut self.units[index];
        let step = unit.meet.next(seen, now_ms);
        unit.pending = step;
        if seen == Seen::Matched && step != Step::Restore {
            return Err(violation(
                "MeetRecompiledUploaded",
                seed,
                format!(
                    "unit {index} found key {} version {} uploaded and took {step:?}",
                    unit.key, unit.version
                ),
            ));
        }
        if !unit.may_wait && matches!(step, Step::Wait { .. }) {
            return Err(violation(
                "MeetNestedWaited",
                seed,
                format!("unit {index} runs under a held lease and waits on key {}", unit.key),
            ));
        }
        if unit.table.is_none() && matches!(step, Step::Wait { .. }) {
            return Err(violation(
                "MeetWaitedWithoutServer",
                seed,
                format!("unit {index} has no lease server and waits"),
            ));
        }
        if unit.meet.waited_ms() > MEET_WAIT_MILLISECONDS_MAX {
            return Err(violation(
                "MeetWaitedPastBound",
                seed,
                format!(
                    "unit {index} waited {} ms on key {}, over {MEET_WAIT_MILLISECONDS_MAX}",
                    unit.meet.waited_ms(),
                    unit.key
                ),
            ));
        }
        let elapsed_ms = now_ms - unit.arrived_ms;
        let slack_ms = (unit.meet.polls() + 4) * IO_MILLISECONDS_MAX + MEET_POLL_MILLISECONDS_MAX;
        if matches!(step, Step::Restore | Step::Compile { .. }) && elapsed_ms > MEET_WAIT_MILLISECONDS_MAX + slack_ms {
            return Err(violation(
                "MeetDecidedPastBound",
                seed,
                format!(
                    "unit {index} decided after {elapsed_ms} ms on key {} ({} polls)",
                    unit.key,
                    unit.meet.polls()
                ),
            ));
        }
        match step {
            Step::Wait { millis } => {
                assert!(millis <= MEET_POLL_MILLISECONDS_MAX);
                let latency = self.io_ms();
                self.schedule(now_ms + millis + latency, Event::Step(index));
            }
            Step::Claim | Step::Lookup => {
                let latency = self.io_ms();
                self.schedule(now_ms + latency, Event::Step(index));
            }
            Step::Restore => {
                if !self.visible(index) {
                    let unit = &self.units[index];
                    return Err(violation(
                        "MeetRestoredMissing",
                        seed,
                        format!(
                            "unit {index} restored key {} version {} that nobody uploaded",
                            unit.key, unit.version
                        ),
                    ));
                }
                if self.units[index].meet.granted() {
                    self.release(index, now_ms)?;
                }
                self.units[index].state = State::Done;
                self.coalesced += 1;
            }
            Step::Compile { leased } => self.compile(index, leased, now_ms)?,
        }
        Ok(())
    }

    fn compile(&mut self, index: usize, leased: bool, now_ms: u64) -> Result<(), Violation> {
        self.compiled += 1;
        let granted = self.units[index].meet.granted();
        if leased && self.units[index].meet.polls() > 0 {
            return Err(violation(
                "MeetSerializesMisses",
                self.seed,
                format!(
                    "unit {index} of key {} version {} waited {} polls, missed its lookup and compiled holding the lease",
                    self.units[index].key,
                    self.units[index].version,
                    self.units[index].meet.polls()
                ),
            ));
        }
        if granted && !leased {
            self.release(index, now_ms)?;
        }
        let unit = &mut self.units[index];
        unit.state = State::Compiling;
        unit.leased = leased && granted;
        unit.holding = unit.leased;
        if unit.holding {
            self.schedule(now_ms + MEET_RENEW_MILLISECONDS, Event::SendRenew(index));
        }
        if self.nesting && self.units[index].holding && self.prng.chance(150) {
            let machine = self.units[index].machine;
            let key = self.prng.below(KEYS_MAX) as usize;
            let version = self.prng.below(VERSIONS_MAX);
            let at_ms = now_ms + self.io_ms();
            self.arrive(machine, key, version, false, at_ms);
        }
        let unit = &self.units[index];
        match unit.fate {
            Fate::Store => self.schedule(now_ms + unit.compile_ms, Event::Compiled(index)),
            Fate::Crash => {
                let at_ms = now_ms + self.prng.below(unit.compile_ms + 1);
                self.schedule(at_ms, Event::Compiled(index));
            }
            Fate::Hang => self.units[index].state = State::Hung,
        }
        Ok(())
    }

    fn release(&mut self, index: usize, now_ms: u64) -> Result<(), Violation> {
        let seed = self.seed;
        let unit = &self.units[index];
        if unit.state == State::Finishing && unit.fate == Fate::Store && !self.visible(index) {
            return Err(violation(
                "MeetReleasedBeforeUpload",
                seed,
                format!(
                    "unit {index} released key {} version {} before its upload landed",
                    unit.key, unit.version
                ),
            ));
        }
        self.units[index].holding = false;
        if let Some(table) = self.units[index].table {
            self.decide(index, Verb::Release, table, now_ms)?;
        }
        Ok(())
    }

    fn advance(&mut self, index: usize, now_ms: u64) -> Result<(), Violation> {
        while !self.units[index].finishing.is_empty() {
            match self.units[index].finishing.remove(0) {
                Finish::Upload => {
                    let at_ms = now_ms + self.units[index].upload_ms;
                    self.schedule(at_ms, Event::Uploaded(index));
                    return Ok(());
                }
                Finish::Release => {
                    if self.units[index].leased {
                        self.release(index, now_ms)?;
                    }
                }
            }
        }
        self.units[index].holding = false;
        self.units[index].state = State::Done;
        Ok(())
    }

    fn compiled_event(&mut self, index: usize, now_ms: u64) -> Result<(), Violation> {
        assert_eq!(self.units[index].state, State::Compiling);
        match self.units[index].fate {
            Fate::Store => {
                self.units[index].state = State::Finishing;
                self.units[index].finishing = meet::finishing().to_vec();
                self.advance(index, now_ms)
            }
            Fate::Crash => {
                self.units[index].state = State::Crashed;
                self.units[index].holding = false;
                Ok(())
            }
            Fate::Hang => unreachable!("a hung unit never finishes"),
        }
    }

    fn drain(&mut self) -> Result<(), Violation> {
        while let Some(((now_ms, _), event)) = self.queue.pop_first() {
            self.events += 1;
            assert!(self.events <= EVENTS_MAX, "meet simulation past {EVENTS_MAX} events");
            match event {
                Event::Step(index) => self.step(index, now_ms)?,
                Event::Compiled(index) => self.compiled_event(index, now_ms)?,
                Event::Uploaded(index) => {
                    let unit = &self.units[index];
                    self.stored.insert((unit.key, unit.version));
                    self.advance(index, now_ms)?;
                }
                Event::SendRenew(index) => {
                    if self.units[index].holding {
                        let delay_ms = self.io_ms() + self.prng.below(RENEW_DELAY_MILLISECONDS_MAX);
                        self.schedule(now_ms + delay_ms, Event::DeliverRenew(index));
                    }
                }
                Event::DeliverRenew(index) => {
                    let table = self.units[index].table.expect("a sent renewal has a table");
                    let answer = self.decide(index, Verb::Renew, table, now_ms)?;
                    if !matches!(answer, Answer::Granted { .. }) {
                        self.units[index].holding = false;
                    } else if self.units[index].holding {
                        self.schedule(now_ms + MEET_RENEW_MILLISECONDS, Event::SendRenew(index));
                    }
                }
                Event::Jump(table, millis) => self.offsets[table] += millis,
            }
        }
        Ok(())
    }
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x6d65_6574);
    let machines = 1 + prng.below(MACHINES_MAX) as usize;
    let tiers = prng.below(TIERS_MAX + 1) as usize;
    let origin_old = prng.chance(100);
    let paths: Vec<Path> = (0..machines)
        .map(|_| match prng.below(4) {
            0 if tiers > 0 => Path::Forward,
            1 if tiers > 0 => Path::Local(prng.below(tiers as u64) as usize),
            _ => Path::Direct,
        })
        .collect();
    let tables = 1 + MACHINES_MAX as usize + TIERS_MAX as usize;
    let mut world = World {
        seed,
        prng,
        origin_old,
        paths,
        tables: (0..tables).map(|_| Table::default()).collect(),
        offsets: vec![0; tables],
        shadow: vec![BTreeMap::new(); tables],
        units: Vec::new(),
        stored: BTreeSet::new(),
        queue: BTreeMap::new(),
        sequence: 0,
        events: 0,
        compiled: 0,
        coalesced: 0,
        nesting: true,
    };
    let units = UNITS_MIN + world.prng.below(UNITS_MAX - UNITS_MIN + 1);
    let clusters: Vec<u64> = (0..KEYS_MAX).map(|_| world.prng.below(ARRIVAL_MILLISECONDS_MAX)).collect();
    for _ in 0..units {
        let machine = world.prng.below(machines as u64) as usize;
        let key = world.prng.below(KEYS_MAX) as usize;
        let version = if world.prng.chance(700) {
            0
        } else {
            world.prng.below(VERSIONS_MAX)
        };
        let at_ms = if world.prng.chance(700) {
            clusters[key] + world.prng.below(CLUSTER_MILLISECONDS_MAX)
        } else {
            world.prng.below(ARRIVAL_MILLISECONDS_MAX)
        };
        world.arrive(machine, key, version, true, at_ms);
    }
    for _ in 0..world.prng.below(CLOCK_JUMPS_MAX + 1) {
        let table = world.prng.below(tables as u64) as usize;
        let millis = world.prng.below(CLOCK_JUMP_MILLISECONDS_MAX);
        let at_ms = world.prng.below(ARRIVAL_MILLISECONDS_MAX);
        world.schedule(at_ms, Event::Jump(table, millis));
    }
    world.drain()?;
    for (index, unit) in world.units.iter().enumerate() {
        let state = unit.state;
        assert!(
            matches!(state, State::Done | State::Crashed | State::Hung),
            "unit {index} ended {state:?}"
        );
        assert!(!unit.holding || state == State::Hung || state == State::Done);
    }
    let final_ms = ARRIVAL_MILLISECONDS_MAX
        + CLUSTER_MILLISECONDS_MAX
        + MEET_WAIT_MILLISECONDS_MAX
        + COMPILE_MILLISECONDS_MAX
        + MEET_HOLD_MILLISECONDS_MAX
        + 2 * MEET_TTL_MILLISECONDS_DEFAULT;
    world.nesting = false;
    let unstored: Vec<(usize, u64)> = (0..KEYS_MAX as usize)
        .flat_map(|key| (0..VERSIONS_MAX).map(move |version| (key, version)))
        .filter(|pair| !world.stored.contains(pair))
        .collect();
    for (key, version) in unstored {
        let machine = world.prng.below(machines as u64) as usize;
        let probe = world.arrive(machine, key, version, true, final_ms);
        world.units[probe].fate = Fate::Store;
        world.drain()?;
        let unit = &world.units[probe];
        let served = world.route(machine).is_some();
        if served && (!unit.leased || unit.meet.polls() > 0) {
            let hung = world
                .units
                .iter()
                .any(|other| other.key == key && other.version == version && other.state == State::Hung);
            return Err(violation(
                "MeetLeaseNotTakenOver",
                seed,
                format!(
                    "a unit of key {key} version {version} arriving after every lease ran out (hung holder {hung}) polled {} times and compiled leased={}",
                    unit.meet.polls(),
                    unit.leased
                ),
            ));
        }
    }
    stats.keys += world.units.len() as u64;
    assert!(world.compiled + world.coalesced <= world.units.len() as u64);
    Ok(())
}
