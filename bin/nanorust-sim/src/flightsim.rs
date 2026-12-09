use crate::{Stats, Violation};
use nanorust::flight::{
    Flight, Holder, LEASE_AGE_MILLISECONDS_MAX, LEASE_POLL_MILLISECONDS_MAX, LEASE_WAIT_MILLISECONDS_MAX, Probe, Seen, Step,
};
use nanorust_sim_core::{Check, Prng};
use std::collections::{BTreeMap, BTreeSet};

pub const KEYS_MAX: u64 = 3;
pub const VERSIONS_MAX: u64 = 2;
pub const UNITS_MIN: u64 = 6;
pub const UNITS_MAX: u64 = 24;
pub const COMPILE_MILLISECONDS_MAX: u64 = 15 * 60 * 1000;
pub const ARRIVAL_MILLISECONDS_MAX: u64 = 3 * 60 * 60 * 1000;
pub const CLUSTER_MILLISECONDS_MAX: u64 = 2_000;
pub const IO_MILLISECONDS_MAX: u64 = 3;
pub const CLOCK_JUMPS_MAX: u64 = 4;
pub const CLOCK_JUMP_MILLISECONDS_MAX: u64 = 2 * 60 * 60 * 1000;
pub const WALL_EPOCH_MILLISECONDS: u64 = 1_800_000_000_000;
pub const EVENTS_MAX: u64 = 8_000_000;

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
    Flying,
    Compiling,
    Done,
    Crashed,
    Hung,
}

struct Inode {
    locked_by: Option<usize>,
    record: Option<Holder>,
    created_ms: u64,
}

struct Unit {
    key: usize,
    version: u64,
    pid: u32,
    may_wait: bool,
    arrived_ms: u64,
    flight: Flight,
    pending: Step,
    seen: Seen,
    state: State,
    lock: Option<usize>,
    leased_on: Option<usize>,
    steps: u64,
    fate: Fate,
    compile_ms: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Event {
    Step(usize),
    Finish(usize),
    Jump(usize),
}

struct World {
    seed: u64,
    prng: Prng,
    units: Vec<Unit>,
    inodes: Vec<Inode>,
    paths: BTreeMap<usize, usize>,
    stored: BTreeSet<(usize, u64)>,
    queue: BTreeMap<(u64, u64), Event>,
    sequence: u64,
    offset_ms: i64,
    jumps: Vec<i64>,
    events: u64,
    coalesced: u64,
    compiled: u64,
    nesting: bool,
}

impl World {
    fn wall(&self, mono_ms: u64) -> u64 {
        u64::try_from((mono_ms as i64 + self.offset_ms).max(0)).expect("wall clock is not negative")
    }

    fn schedule(&mut self, at_ms: u64, event: Event) {
        self.sequence += 1;
        self.queue.insert((at_ms, self.sequence), event);
    }

    fn io_ms(&mut self) -> u64 {
        self.prng.below(IO_MILLISECONDS_MAX + 1)
    }

    fn arrive(&mut self, key: usize, version: u64, may_wait: bool, at_ms: u64) -> usize {
        let index = self.units.len();
        let fate = match self.prng.below(24) {
            0 | 1 => Fate::Crash,
            2 => Fate::Hang,
            _ => Fate::Store,
        };
        let compile_ms = 1 + if self.prng.chance(100) {
            self.prng.below(COMPILE_MILLISECONDS_MAX)
        } else {
            self.prng.below(30_000)
        };
        self.units.push(Unit {
            key,
            version,
            pid: u32::try_from(1000 + index).expect("pid fits u32"),
            may_wait,
            arrived_ms: at_ms,
            flight: Flight::new(may_wait, at_ms),
            pending: Step::Acquire,
            seen: Seen::Start,
            state: State::Flying,
            lock: None,
            leased_on: None,
            steps: 0,
            fate,
            compile_ms,
        });
        self.schedule(at_ms, Event::Step(index));
        index
    }

    fn release(&mut self, index: usize) {
        if let Some(inode) = self.units[index].lock.take() {
            assert_eq!(self.inodes[inode].locked_by, Some(index));
            self.inodes[inode].locked_by = None;
        }
    }

    fn observe(&self, key: usize) -> Probe {
        match self.paths.get(&key) {
            None => Probe::Absent,
            Some(&inode) => {
                let file = &self.inodes[inode];
                match file.locked_by {
                    None => Probe::Unlocked(file.record),
                    Some(_) => Probe::Locked {
                        started_ms: file.record.map_or(file.created_ms, |holder| holder.started_ms),
                    },
                }
            }
        }
    }

    fn perform(&mut self, index: usize, now_ms: u64) -> Seen {
        let key = self.units[index].key;
        match self.units[index].pending {
            Step::Acquire => {
                let wall_ms = self.wall(now_ms);
                let inode = match self.paths.get(&key) {
                    Some(&inode) => inode,
                    None => {
                        self.inodes.push(Inode {
                            locked_by: None,
                            record: None,
                            created_ms: wall_ms,
                        });
                        self.paths.insert(key, self.inodes.len() - 1);
                        self.inodes.len() - 1
                    }
                };
                if self.inodes[inode].locked_by.is_none() {
                    self.inodes[inode].locked_by = Some(index);
                    self.units[index].lock = Some(inode);
                    Seen::Acquired(Probe::Unlocked(self.inodes[inode].record))
                } else {
                    Seen::Acquired(self.observe(key))
                }
            }
            Step::Wait { .. } => Seen::Probed(self.observe(key)),
            Step::Break => {
                self.paths.remove(&key);
                Seen::Broken
            }
            Step::Lookup => {
                if self.stored.contains(&(key, self.units[index].version)) {
                    Seen::Matched
                } else {
                    Seen::Missed
                }
            }
            Step::Restore | Step::Compile { .. } => unreachable!("a terminal step performs nothing"),
        }
    }

    fn holders(&self, key: usize) -> Vec<usize> {
        let Some(&current) = self.paths.get(&key) else {
            return Vec::new();
        };
        (0..self.units.len())
            .filter(|&index| {
                let unit = &self.units[index];
                unit.key == key && matches!(unit.state, State::Compiling | State::Hung) && unit.leased_on == Some(current)
            })
            .collect()
    }

    fn step(&mut self, index: usize, now_ms: u64) -> Result<(), Violation> {
        let seed = self.seed;
        let seen = self.perform(index, now_ms);
        let wall_ms = self.wall(now_ms);
        let unit = &mut self.units[index];
        unit.steps += 1;
        let step = unit.flight.next(seen, now_ms, wall_ms);
        unit.seen = seen;
        unit.pending = step;
        if seen == Seen::Matched && step != Step::Restore {
            return Err(violation(
                "FlightRecompiledCoalesced",
                seed,
                format!("unit {index} woke to a matching manifest of key {} and took {step:?}", unit.key),
            ));
        }
        if !unit.may_wait && matches!(step, Step::Wait { .. }) {
            return Err(violation(
                "FlightNestedWaited",
                seed,
                format!("unit {index} runs under a held lease and waits on key {}", unit.key),
            ));
        }
        if unit.flight.waited_ms() > LEASE_WAIT_MILLISECONDS_MAX {
            return Err(violation(
                "FlightWaitedPastBound",
                seed,
                format!(
                    "unit {index} waited {} ms on key {}, over {LEASE_WAIT_MILLISECONDS_MAX}",
                    unit.flight.waited_ms(),
                    unit.key
                ),
            ));
        }
        let keeps_lock = step == Step::Compile { leased: true };
        if !keeps_lock {
            self.release(index);
        }
        match step {
            Step::Wait { millis } => {
                assert!(millis <= LEASE_POLL_MILLISECONDS_MAX);
                self.schedule(now_ms + millis, Event::Step(index));
            }
            Step::Acquire | Step::Break | Step::Lookup => {
                let latency = self.io_ms();
                self.schedule(now_ms + latency, Event::Step(index));
            }
            Step::Restore => {
                let unit = &self.units[index];
                if !self.stored.contains(&(unit.key, unit.version)) {
                    return Err(violation(
                        "FlightRestoredOtherManifest",
                        seed,
                        format!(
                            "unit {index} restored key {} version {} that no compile stored",
                            unit.key, unit.version
                        ),
                    ));
                }
                self.finished(index, now_ms)?;
                self.units[index].state = State::Done;
                self.coalesced += 1;
            }
            Step::Compile { leased } => {
                self.finished(index, now_ms)?;
                self.compiled += 1;
                let key = self.units[index].key;
                if leased {
                    let current = self.paths.get(&key).copied();
                    if let Some(inode) = self.units[index].lock {
                        assert_eq!(Some(inode), current);
                        self.inodes[inode].record = Some(Holder {
                            pid: self.units[index].pid,
                            started_ms: wall_ms,
                        });
                    }
                    self.units[index].leased_on = current;
                }
                self.units[index].state = State::Compiling;
                let holders = self.holders(key);
                if holders.len() > 1 {
                    return Err(violation(
                        "FlightTwoHolders",
                        seed,
                        format!("units {holders:?} all hold the lease of key {key}"),
                    ));
                }
                if self.nesting && leased && self.units[index].may_wait && self.prng.chance(150) {
                    let nested_key = self.prng.below(KEYS_MAX) as usize;
                    let version = self.prng.below(VERSIONS_MAX);
                    let at_ms = now_ms + 1 + self.io_ms();
                    self.arrive(nested_key, version, false, at_ms);
                }
                let unit = &self.units[index];
                match unit.fate {
                    Fate::Store => {
                        let at_ms = now_ms + unit.compile_ms;
                        self.schedule(at_ms, Event::Finish(index));
                    }
                    Fate::Crash => {
                        let at_ms = now_ms + self.prng.below(unit.compile_ms + 1);
                        self.schedule(at_ms, Event::Finish(index));
                    }
                    Fate::Hang => self.units[index].state = State::Hung,
                }
            }
        }
        Ok(())
    }

    fn finished(&self, index: usize, now_ms: u64) -> Result<(), Violation> {
        let unit = &self.units[index];
        let elapsed_ms = now_ms - unit.arrived_ms;
        let slack_ms = unit.steps * IO_MILLISECONDS_MAX + LEASE_POLL_MILLISECONDS_MAX;
        if elapsed_ms > LEASE_WAIT_MILLISECONDS_MAX + slack_ms {
            return Err(violation(
                "FlightWaitedPastBound",
                self.seed,
                format!(
                    "unit {index} decided after {elapsed_ms} ms on key {} ({} waits, {} polls)",
                    unit.key,
                    unit.flight.waits(),
                    unit.flight.polls()
                ),
            ));
        }
        Ok(())
    }

    fn finish(&mut self, index: usize) {
        assert_eq!(self.units[index].state, State::Compiling);
        match self.units[index].fate {
            Fate::Store => {
                let unit = &self.units[index];
                self.stored.insert((unit.key, unit.version));
                if unit.lock.is_some() && self.paths.get(&unit.key).copied() == unit.lock {
                    self.paths.remove(&unit.key);
                }
                self.units[index].state = State::Done;
            }
            Fate::Crash => self.units[index].state = State::Crashed,
            Fate::Hang => unreachable!("a hung unit never finishes"),
        }
        self.release(index);
    }

    fn drain(&mut self) -> Result<(), Violation> {
        while let Some(((now_ms, _), event)) = self.queue.pop_first() {
            self.events += 1;
            assert!(self.events <= EVENTS_MAX, "flight simulation past {EVENTS_MAX} events");
            match event {
                Event::Step(index) => self.step(index, now_ms)?,
                Event::Finish(index) => self.finish(index),
                Event::Jump(at) => self.offset_ms += self.jumps[at],
            }
        }
        Ok(())
    }
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut world = World {
        seed,
        prng: Prng::new(seed ^ 0x666c_6967_6874),
        units: Vec::new(),
        inodes: Vec::new(),
        paths: BTreeMap::new(),
        stored: BTreeSet::new(),
        queue: BTreeMap::new(),
        sequence: 0,
        offset_ms: WALL_EPOCH_MILLISECONDS as i64,
        jumps: Vec::new(),
        events: 0,
        coalesced: 0,
        compiled: 0,
        nesting: true,
    };
    let units = UNITS_MIN + world.prng.below(UNITS_MAX - UNITS_MIN + 1);
    let clusters: Vec<u64> = (0..KEYS_MAX).map(|_| world.prng.below(ARRIVAL_MILLISECONDS_MAX)).collect();
    for _ in 0..units {
        let key = world.prng.below(KEYS_MAX) as usize;
        let version = if world.prng.chance(700) {
            0
        } else {
            world.prng.below(VERSIONS_MAX)
        };
        let at_ms = if world.prng.chance(600) {
            clusters[key] + world.prng.below(CLUSTER_MILLISECONDS_MAX)
        } else {
            world.prng.below(ARRIVAL_MILLISECONDS_MAX)
        };
        world.arrive(key, version, true, at_ms);
    }
    for at in 0..world.prng.below(CLOCK_JUMPS_MAX + 1) as usize {
        let size = world.prng.below(CLOCK_JUMP_MILLISECONDS_MAX) as i64;
        world.jumps.push(if world.prng.chance(500) { size } else { -size });
        let at_ms = world.prng.below(ARRIVAL_MILLISECONDS_MAX);
        world.schedule(at_ms, Event::Jump(at));
    }
    world.drain()?;
    for (index, unit) in world.units.iter().enumerate() {
        let state = unit.state;
        assert!(
            matches!(state, State::Done | State::Crashed | State::Hung),
            "unit {index} ended {state:?}"
        );
    }
    let last_ms = world
        .queue
        .keys()
        .next()
        .map_or(0, |(at, _)| *at)
        .max(ARRIVAL_MILLISECONDS_MAX + COMPILE_MILLISECONDS_MAX);
    let final_ms = last_ms + LEASE_AGE_MILLISECONDS_MAX + LEASE_WAIT_MILLISECONDS_MAX + 1;
    let newest_ms = world
        .inodes
        .iter()
        .filter_map(|inode| inode.record.map(|holder| holder.started_ms))
        .max()
        .unwrap_or(0);
    let wanted_ms = newest_ms.max(world.wall(final_ms)) + LEASE_AGE_MILLISECONDS_MAX + 1;
    world.offset_ms = wanted_ms as i64 - final_ms as i64;
    world.nesting = false;
    for key in 0..KEYS_MAX as usize {
        let hung = world.holders(key).iter().any(|&index| world.units[index].state == State::Hung);
        let crashed = world.units.iter().any(|unit| unit.key == key && unit.state == State::Crashed);
        let probe = world.arrive(key, VERSIONS_MAX, true, final_ms);
        world.units[probe].fate = Fate::Store;
        world.drain()?;
        let unit = &world.units[probe];
        if unit.leased_on.is_none() || unit.flight.waits() > 0 {
            let reason = if hung {
                "a hung holder"
            } else if crashed {
                "a crashed holder"
            } else {
                "an earlier holder"
            };
            return Err(violation(
                "FlightLeaseNotTakenOver",
                seed,
                format!(
                    "a unit of key {key} arriving {LEASE_AGE_MILLISECONDS_MAX} ms after {reason} waited {} times and compiled leased={}",
                    unit.flight.waits(),
                    unit.leased_on.is_some()
                ),
            ));
        }
    }
    stats.keys += world.units.len() as u64;
    assert!(world.compiled + world.coalesced <= world.units.len() as u64);
    Ok(())
}
