use crate::{Stats, Violation};
use nanorust::node::{
    self, Activity, Identity, NODE_ENSURE_MILLISECONDS_MAX, NODE_PROBE_MILLISECONDS_MAX, Probe, Seen, Starter, Step, Watch,
};
use nanorust::sha256::Digest;
use nanorust_sim_core::{Check, Prng};
use std::collections::BTreeMap;

pub const STARTERS_MIN: u64 = 4;
pub const STARTERS_MAX: u64 = 24;
pub const CLUSTERS_MAX: u64 = 3;
pub const ARRIVAL_MILLISECONDS_MAX: u64 = 120_000;
pub const CLUSTER_MILLISECONDS_MAX: u64 = 40;
pub const BUILD_MILLISECONDS_MAX: u64 = 30_000;
pub const READY_MILLISECONDS_MAX: u64 = 2_500;
pub const READY_FAST_MILLISECONDS_MAX: u64 = 150;
pub const FORWARD_MILLISECONDS_MAX: u64 = 40_000;
pub const HANG_MILLISECONDS_MAX: u64 = 20_000;
pub const FAULT_MILLISECONDS_MAX: u64 = 60_000;
pub const IDLE_MILLISECONDS_MIN: u64 = 1_000;
pub const IDLE_MILLISECONDS_MAX: u64 = 15_000;
pub const UPLOADS_MAX: u64 = 4;
pub const WATCH_MILLISECONDS: u64 = 500;
pub const EVENTS_MAX: u64 = 1_000_000;
pub const FAULT_RATES_PER_MILLE: [u64; 4] = [0, 20, 100, 300];

fn violation(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn stamp_of(version: u64) -> Digest {
    node::stamp(1, version, 4096, 0)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Starting,
    Serving,
    Wedged,
    Exited,
    Dead,
}

struct Daemon {
    pid: u32,
    version: u64,
    state: State,
    spawner: usize,
    open: usize,
    pending: usize,
    last_ms: u64,
    retired_ms: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Outcome {
    Running,
    Used(usize),
    Direct,
    Hung,
}

struct Proc {
    version: u64,
    hangs: bool,
    arrived_ms: u64,
    starter: Starter,
    child: Option<usize>,
    locked: bool,
    spawn_failed: bool,
    outcome: Outcome,
    probe_ms: u64,
    probed: (Probe, Option<usize>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Event {
    Arrive(usize),
    Probed(usize),
    Waited(usize),
    Ready(usize),
    Fault(usize),
    Watch(usize),
    Forward(usize),
    Upload(usize),
    Leave(usize),
    Die(usize),
    Upgrade,
}

struct Faults {
    spawn_fail: u64,
    slow_ready: u64,
    exits: u64,
    crash: u64,
    wedge: u64,
    hung: u64,
}

struct World {
    seed: u64,
    prng: Prng,
    faults: Faults,
    bound_ms: u64,
    procs: Vec<Proc>,
    daemons: Vec<Daemon>,
    path: Option<usize>,
    lock: Option<usize>,
    failed_ms: Option<u64>,
    version: u64,
    queue: BTreeMap<(u64, u64), Event>,
    sequence: u64,
    events: u64,
    now_ms: u64,
}

impl World {
    fn schedule(&mut self, at_ms: u64, event: Event) {
        self.sequence += 1;
        self.queue.insert((at_ms, self.sequence), event);
    }

    fn release(&mut self, index: usize) {
        if self.lock == Some(index) {
            self.lock = None;
        }
        self.procs[index].locked = false;
    }

    fn probe_now(&mut self) -> (Probe, Option<usize>) {
        let Some(target) = self.path else { return (Probe::Silent, None) };
        let now_ms = self.now_ms;
        let daemon = &mut self.daemons[target];
        if daemon.state != State::Serving {
            return (Probe::Silent, Some(target));
        }
        daemon.last_ms = now_ms;
        let identity = Identity {
            pid: daemon.pid,
            stamp: stamp_of(daemon.version),
        };
        (Probe::Answered(identity), Some(target))
    }

    fn probe_cost_ms(&mut self) -> u64 {
        match self.path.map(|target| self.daemons[target].state) {
            Some(State::Serving) => self.prng.below(3),
            Some(State::Wedged) => NODE_PROBE_MILLISECONDS_MAX,
            _ => self.prng.below(2),
        }
    }

    fn check_single(&self, index: usize) -> Result<(), Violation> {
        let version = self.procs[index].version;
        for (other, daemon) in self.daemons.iter().enumerate() {
            if daemon.version != version {
                continue;
            }
            let readied = daemon.state == State::Starting && self.procs[daemon.spawner].outcome == Outcome::Running;
            let healthy = daemon.state == State::Serving && self.path == Some(other) && daemon.retired_ms.is_none();
            if readied || healthy {
                return Err(violation(
                    "node-two-daemons",
                    self.seed,
                    format!(
                        "starter {index} spawns at {} ms while daemon {other} is {:?}",
                        self.now_ms, daemon.state
                    ),
                ));
            }
        }
        Ok(())
    }

    fn finish(&mut self, index: usize, outcome: Outcome) -> Result<(), Violation> {
        self.release(index);
        self.procs[index].outcome = outcome;
        let proc = &self.procs[index];
        let took_ms = self.now_ms - proc.arrived_ms;
        if took_ms > NODE_ENSURE_MILLISECONDS_MAX || proc.starter.spent_ms() > NODE_ENSURE_MILLISECONDS_MAX {
            return Err(violation(
                "node-ensure-slow",
                self.seed,
                format!("starter {index} took {took_ms} ms (counted {} ms)", proc.starter.spent_ms()),
            ));
        }
        Ok(())
    }

    fn use_daemon(&mut self, index: usize) -> Result<(), Violation> {
        let (probe, target) = self.procs[index].probed;
        let version = self.procs[index].version;
        let fit = match (probe, target) {
            (Probe::Answered(identity), Some(target)) => {
                let daemon = &self.daemons[target];
                (daemon.state == State::Serving && daemon.version == version && identity.pid == daemon.pid).then_some(target)
            }
            _ => None,
        };
        let Some(target) = fit else {
            let state = target.map(|target| self.daemons[target].state);
            return Err(violation(
                "node-uses-unusable",
                self.seed,
                format!("starter {index} of version {version} uses {probe:?} of daemon {target:?} in {state:?}"),
            ));
        };
        self.finish(index, Outcome::Used(target))?;
        let daemon = &mut self.daemons[target];
        daemon.open += 1;
        daemon.last_ms = self.now_ms;
        let build_ms = self.prng.between(1, BUILD_MILLISECONDS_MAX);
        for _ in 0..self.prng.below(UPLOADS_MAX + 1) {
            let at_ms = self.now_ms + self.prng.below(build_ms);
            self.schedule(at_ms, Event::Upload(index));
        }
        self.schedule(self.now_ms + build_ms, Event::Leave(index));
        Ok(())
    }

    fn direct(&mut self, index: usize) -> Result<(), Violation> {
        let proc = &self.procs[index];
        if proc.locked && !proc.starter.spawned() && !proc.spawn_failed {
            return Err(violation(
                "node-gave-up-unspawned",
                self.seed,
                format!("starter {index} held the lock and went direct without starting a daemon"),
            ));
        }
        if let Some(child) = self.procs[index].child.take() {
            let daemon = &mut self.daemons[child];
            if matches!(daemon.state, State::Starting | State::Serving | State::Wedged) {
                daemon.state = State::Dead;
            }
            self.failed_ms = Some(self.now_ms);
        }
        if self.procs[index].spawn_failed {
            self.failed_ms = Some(self.now_ms);
        }
        self.finish(index, Outcome::Direct)
    }

    fn advance(&mut self, index: usize, first: Seen) -> Result<(), Violation> {
        let mut seen = first;
        loop {
            let mine = stamp_of(self.procs[index].version);
            let step = self.procs[index].starter.next(seen, &mine);
            match step {
                Step::Probe => {
                    let cost_ms = self.probe_cost_ms();
                    self.procs[index].probe_ms = cost_ms;
                    self.schedule(self.now_ms + cost_ms, Event::Probed(index));
                    return Ok(());
                }
                Step::Lock => {
                    if self.lock.is_some() {
                        seen = Seen::LockBusy;
                        continue;
                    }
                    self.lock = Some(index);
                    self.procs[index].locked = true;
                    if self.procs[index].hangs {
                        self.procs[index].outcome = Outcome::Hung;
                        let hang_ms = self.prng.between(1, HANG_MILLISECONDS_MAX);
                        self.schedule(self.now_ms + hang_ms, Event::Die(index));
                        return Ok(());
                    }
                    seen = Seen::Locked;
                }
                Step::Wait { millis } => {
                    self.schedule(self.now_ms + millis, Event::Waited(index));
                    return Ok(());
                }
                Step::Spawn => {
                    self.check_single(index)?;
                    if self.prng.chance(self.faults.spawn_fail) {
                        self.procs[index].spawn_failed = true;
                        seen = Seen::SpawnFailed;
                        continue;
                    }
                    let daemon = self.daemons.len();
                    self.daemons.push(Daemon {
                        pid: 1000 + daemon as u32,
                        version: self.procs[index].version,
                        state: State::Starting,
                        spawner: index,
                        open: 0,
                        pending: 0,
                        last_ms: self.now_ms,
                        retired_ms: None,
                    });
                    self.procs[index].child = Some(daemon);
                    let ready_ms = if self.prng.chance(self.faults.slow_ready) {
                        self.prng.between(node::NODE_READY_MILLISECONDS_MAX / 2, READY_MILLISECONDS_MAX)
                    } else {
                        self.prng.between(1, READY_FAST_MILLISECONDS_MAX)
                    };
                    self.schedule(self.now_ms + ready_ms, Event::Ready(daemon));
                    seen = Seen::Spawned;
                }
                Step::Use => return self.use_daemon(index),
                Step::Direct => return self.direct(index),
            }
        }
    }

    fn child_gone(&self, index: usize) -> bool {
        self.procs[index]
            .child
            .is_some_and(|child| matches!(self.daemons[child].state, State::Exited | State::Dead))
    }

    fn run(&mut self, event: Event) -> Result<(), Violation> {
        match event {
            Event::Arrive(index) => {
                let backed_off = self
                    .failed_ms
                    .is_some_and(|failed_ms| self.now_ms - failed_ms < node::NODE_BACKOFF_MILLISECONDS);
                self.advance(index, Seen::Start { backed_off })
            }
            Event::Probed(index) => {
                let probed = self.probe_now();
                self.procs[index].probed = probed;
                let mine = stamp_of(self.procs[index].version);
                let seen = if self.child_gone(index) && !node::usable(&probed.0, &mine) {
                    Seen::Exited
                } else {
                    Seen::Probed {
                        probe: probed.0,
                        elapsed_ms: self.procs[index].probe_ms,
                    }
                };
                self.advance(index, seen)
            }
            Event::Waited(index) => self.advance(index, Seen::Waited),
            Event::Ready(daemon) => {
                if self.daemons[daemon].state != State::Starting {
                    return Ok(());
                }
                if self.prng.chance(self.faults.exits) {
                    self.daemons[daemon].state = State::Exited;
                    return Ok(());
                }
                self.daemons[daemon].state = State::Serving;
                self.daemons[daemon].last_ms = self.now_ms;
                self.path = Some(daemon);
                self.schedule(self.now_ms + WATCH_MILLISECONDS, Event::Watch(daemon));
                if self.prng.chance(self.faults.crash.max(self.faults.wedge)) {
                    let at_ms = self.now_ms + self.prng.below(FAULT_MILLISECONDS_MAX);
                    self.schedule(at_ms, Event::Fault(daemon));
                }
                Ok(())
            }
            Event::Fault(daemon) => {
                if self.daemons[daemon].state == State::Serving {
                    let crash = self.prng.below(self.faults.crash + self.faults.wedge + 1) < self.faults.crash;
                    self.daemons[daemon].state = if crash { State::Dead } else { State::Wedged };
                }
                Ok(())
            }
            Event::Watch(daemon) => self.watch(daemon),
            Event::Forward(daemon) => {
                let state = self.daemons[daemon].state;
                if state == State::Serving {
                    assert!(self.daemons[daemon].pending > 0);
                    self.daemons[daemon].pending -= 1;
                }
                Ok(())
            }
            Event::Upload(index) => {
                let Outcome::Used(daemon) = self.procs[index].outcome else {
                    return Ok(());
                };
                if self.daemons[daemon].state == State::Serving {
                    self.daemons[daemon].pending += 1;
                    self.daemons[daemon].last_ms = self.now_ms;
                    let at_ms = self.now_ms + self.prng.between(1, FORWARD_MILLISECONDS_MAX);
                    self.schedule(at_ms, Event::Forward(daemon));
                }
                Ok(())
            }
            Event::Leave(index) => {
                let Outcome::Used(daemon) = self.procs[index].outcome else {
                    return Ok(());
                };
                let daemon = &mut self.daemons[daemon];
                if matches!(daemon.state, State::Serving | State::Wedged) {
                    assert!(daemon.open > 0);
                    daemon.open -= 1;
                    daemon.last_ms = self.now_ms;
                }
                Ok(())
            }
            Event::Die(index) => {
                self.release(index);
                Ok(())
            }
            Event::Upgrade => {
                self.version += 1;
                Ok(())
            }
        }
    }

    fn watch(&mut self, index: usize) -> Result<(), Violation> {
        if self.daemons[index].state != State::Serving {
            return Ok(());
        }
        let daemon = &self.daemons[index];
        let current = daemon.retired_ms.is_none() && self.path == Some(index) && daemon.version == self.version;
        let activity = Activity {
            now_ms: self.now_ms,
            last_ms: daemon.last_ms,
            retired_ms: daemon.retired_ms,
            open: daemon.open,
            pending: daemon.pending,
            current,
            bound_ms: self.bound_ms,
        };
        match node::watch(&activity) {
            Watch::Stay => {}
            Watch::Retire => {
                if self.path == Some(index) {
                    self.path = None;
                }
                self.daemons[index].retired_ms = Some(self.now_ms);
            }
            Watch::Exit => {
                let daemon = &self.daemons[index];
                if daemon.pending > 0 || daemon.open > 0 {
                    return Err(violation(
                        "node-forwards-lost",
                        self.seed,
                        format!(
                            "daemon {index} exits at {} ms with {} forwards pending and {} clients open",
                            self.now_ms, daemon.pending, daemon.open
                        ),
                    ));
                }
                self.daemons[index].state = State::Exited;
                return Ok(());
            }
        }
        self.schedule(self.now_ms + WATCH_MILLISECONDS, Event::Watch(index));
        Ok(())
    }
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x6e6f_6465_7469_6572);
    let faults = Faults {
        spawn_fail: *prng.pick(&FAULT_RATES_PER_MILLE),
        slow_ready: *prng.pick(&FAULT_RATES_PER_MILLE),
        exits: *prng.pick(&FAULT_RATES_PER_MILLE),
        crash: *prng.pick(&FAULT_RATES_PER_MILLE),
        wedge: *prng.pick(&FAULT_RATES_PER_MILLE),
        hung: *prng.pick(&FAULT_RATES_PER_MILLE),
    };
    let bound_ms = prng.between(IDLE_MILLISECONDS_MIN, IDLE_MILLISECONDS_MAX);
    let mut world = World {
        seed,
        prng,
        faults,
        bound_ms,
        procs: Vec::new(),
        daemons: Vec::new(),
        path: None,
        lock: None,
        failed_ms: None,
        version: 0,
        queue: BTreeMap::new(),
        sequence: 0,
        events: 0,
        now_ms: 0,
    };
    let clusters: Vec<u64> = (0..=world.prng.below(CLUSTERS_MAX))
        .map(|_| world.prng.below(ARRIVAL_MILLISECONDS_MAX))
        .collect();
    let starters = world.prng.between(STARTERS_MIN, STARTERS_MAX);
    for _ in 0..starters {
        let at_ms = if world.prng.chance(600) {
            *world.prng.pick(&clusters) + world.prng.below(CLUSTER_MILLISECONDS_MAX)
        } else {
            world.prng.below(ARRIVAL_MILLISECONDS_MAX)
        };
        let index = world.procs.len();
        let hangs = world.prng.chance(world.faults.hung);
        world.procs.push(Proc {
            version: 0,
            hangs,
            arrived_ms: at_ms,
            starter: Starter::new(),
            child: None,
            locked: false,
            spawn_failed: false,
            outcome: Outcome::Running,
            probe_ms: 0,
            probed: (Probe::Silent, None),
        });
        world.schedule(at_ms, Event::Arrive(index));
    }
    if world.prng.chance(500) {
        let at_ms = world.prng.below(ARRIVAL_MILLISECONDS_MAX);
        world.schedule(at_ms, Event::Upgrade);
    }
    world.drain_versioned()?;
    for (index, proc) in world.procs.iter().enumerate() {
        if proc.outcome == Outcome::Running {
            return Err(violation("node-starter-stuck", seed, format!("starter {index} never decided")));
        }
    }
    stats.keys += world.procs.len() as u64;
    Ok(())
}

impl World {
    fn drain_versioned(&mut self) -> Result<(), Violation> {
        while let Some(((at_ms, _), event)) = self.queue.pop_first() {
            self.events += 1;
            if self.events > EVENTS_MAX {
                return Err(violation("node-events", self.seed, format!("over {EVENTS_MAX} events")));
            }
            assert!(at_ms >= self.now_ms);
            self.now_ms = at_ms;
            if let Event::Arrive(index) = event {
                self.procs[index].version = self.version;
            }
            self.run(event)?;
        }
        Ok(())
    }
}
