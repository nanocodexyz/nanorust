use crate::sha256::{Digest, Sha256};
use nanorust_sim_core::{Canary, armed};

pub const LEASE_WAIT_MILLISECONDS_MAX: u64 = 10 * 60 * 1000;
pub const LEASE_AGE_MILLISECONDS_MAX: u64 = 30 * 60 * 1000;
pub const LEASE_POLL_MILLISECONDS_MIN: u64 = 2;
pub const LEASE_POLL_MILLISECONDS_MAX: u64 = 50;
pub const LEASE_WAITS_MAX: u32 = 3;
pub const LEASE_BREAKS_MAX: u32 = 1;
pub const LEASE_POLLS_MAX: u64 = LEASE_WAIT_MILLISECONDS_MAX / LEASE_POLL_MILLISECONDS_MAX + 8 * LEASE_WAITS_MAX as u64;
pub const LEASE_STEPS_MAX: u64 = 2 * LEASE_POLLS_MAX + 8 * (LEASE_WAITS_MAX + LEASE_BREAKS_MAX) as u64;
pub const LEASE_RECORD_BYTES_MAX: usize = 128;
pub const LEASE_SCHEMA: &str = "nanorust-lease-v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Holder {
    pub pid: u32,
    pub started_ms: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LeaseError {
    TooLong(usize),
    Schema,
    Field(&'static str),
}

impl std::fmt::Display for LeaseError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LeaseError::TooLong(bytes) => write!(formatter, "lease record of {bytes} bytes is over {LEASE_RECORD_BYTES_MAX}"),
            LeaseError::Schema => write!(formatter, "lease record has no {LEASE_SCHEMA} line"),
            LeaseError::Field(name) => write!(formatter, "lease record has no valid {name}"),
        }
    }
}

impl Holder {
    pub fn encode(&self) -> String {
        assert!(self.pid != 0);
        format!("{LEASE_SCHEMA} {} {}\n", self.pid, self.started_ms)
    }

    pub fn decode(text: &str) -> Result<Holder, LeaseError> {
        if text.len() > LEASE_RECORD_BYTES_MAX {
            return Err(LeaseError::TooLong(text.len()));
        }
        let line = text.strip_suffix('\n').ok_or(LeaseError::Schema)?;
        let mut fields = line.split(' ');
        if fields.next() != Some(LEASE_SCHEMA) {
            return Err(LeaseError::Schema);
        }
        let pid = fields
            .next()
            .and_then(|field| field.parse::<u32>().ok())
            .filter(|pid| *pid != 0)
            .ok_or(LeaseError::Field("pid"))?;
        let started_ms = fields
            .next()
            .and_then(|field| field.parse::<u64>().ok())
            .ok_or(LeaseError::Field("start"))?;
        if fields.next().is_some() {
            return Err(LeaseError::Field("end"));
        }
        Ok(Holder { pid, started_ms })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Probe {
    Absent,
    Unlocked(Option<Holder>),
    Locked { started_ms: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeaseState {
    Free,
    Live,
    Stale,
    Broken,
}

pub fn classify(probe: &Probe, wall_ms: u64) -> LeaseState {
    match probe {
        Probe::Absent | Probe::Unlocked(None) => LeaseState::Free,
        Probe::Unlocked(Some(_)) if armed(Canary::FlightKeepsStaleLease) => LeaseState::Live,
        Probe::Unlocked(Some(_)) => LeaseState::Stale,
        Probe::Locked { started_ms } => {
            let age_ms = wall_ms.saturating_sub(*started_ms);
            if age_ms > LEASE_AGE_MILLISECONDS_MAX && !armed(Canary::FlightNeverBreaks) {
                LeaseState::Broken
            } else {
                LeaseState::Live
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seen {
    Start,
    Acquired(Probe),
    Probed(Probe),
    Broken,
    Matched,
    Missed,
    Unavailable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Acquire,
    Wait { millis: u64 },
    Break,
    Lookup,
    Restore,
    Compile { leased: bool },
}

#[derive(Clone, Debug)]
pub struct Flight {
    may_wait: bool,
    started_ms: u64,
    waited_ms: u64,
    backoff_ms: u64,
    waits: u32,
    breaks: u32,
    polls: u64,
    steps: u64,
    finished: bool,
}

impl Flight {
    pub fn new(may_wait: bool, mono_ms: u64) -> Flight {
        Flight {
            may_wait,
            started_ms: mono_ms,
            waited_ms: 0,
            backoff_ms: LEASE_POLL_MILLISECONDS_MIN,
            waits: 0,
            breaks: 0,
            polls: 0,
            steps: 0,
            finished: false,
        }
    }

    pub fn waited_ms(&self) -> u64 {
        self.waited_ms
    }

    pub fn waits(&self) -> u32 {
        self.waits
    }

    pub fn polls(&self) -> u64 {
        self.polls
    }

    fn remaining_ms(&self, mono_ms: u64) -> u64 {
        let elapsed_ms = mono_ms.saturating_sub(self.started_ms).max(self.waited_ms);
        LEASE_WAIT_MILLISECONDS_MAX.saturating_sub(elapsed_ms)
    }

    fn poll(&mut self, mono_ms: u64) -> Step {
        let unbounded = armed(Canary::FlightWaitsUnbounded);
        let remaining_ms = if unbounded {
            LEASE_POLL_MILLISECONDS_MAX
        } else {
            self.remaining_ms(mono_ms)
        };
        if remaining_ms == 0 || self.polls >= LEASE_POLLS_MAX {
            return self.finish(Step::Compile { leased: false });
        }
        let jitter_ms = if self.backoff_ms >= 4 {
            let quarter = self.backoff_ms / 4;
            let hash = mono_ms.wrapping_mul(0x517c_c1b7_2722_0a95) >> 58;
            hash.min(quarter)
        } else {
            0
        };
        let millis = (self.backoff_ms + jitter_ms).min(LEASE_POLL_MILLISECONDS_MAX).min(remaining_ms);
        assert!(millis > 0);
        self.backoff_ms = (self.backoff_ms * 2).min(LEASE_POLL_MILLISECONDS_MAX);
        self.polls += 1;
        self.waited_ms += millis;
        Step::Wait { millis }
    }

    fn held(&mut self, mono_ms: u64) -> Step {
        let may_wait = self.may_wait || armed(Canary::FlightNestedWaits);
        if !may_wait || self.waits >= LEASE_WAITS_MAX || self.remaining_ms(mono_ms) == 0 {
            return self.finish(Step::Compile { leased: false });
        }
        self.waits += 1;
        self.poll(mono_ms)
    }

    fn broken(&mut self, mono_ms: u64) -> Step {
        if self.breaks >= LEASE_BREAKS_MAX {
            return self.held(mono_ms);
        }
        self.breaks += 1;
        Step::Break
    }

    fn finish(&mut self, step: Step) -> Step {
        assert!(matches!(step, Step::Restore | Step::Compile { .. }));
        self.finished = true;
        step
    }

    pub fn next(&mut self, seen: Seen, mono_ms: u64, wall_ms: u64) -> Step {
        assert!(!self.finished, "a finished flight takes no step");
        self.steps += 1;
        assert!(self.steps <= LEASE_STEPS_MAX, "flight past {LEASE_STEPS_MAX} steps");
        let step = match seen {
            Seen::Start | Seen::Broken => Step::Acquire,
            Seen::Unavailable => self.finish(Step::Compile { leased: false }),
            Seen::Acquired(probe) => match classify(&probe, wall_ms) {
                LeaseState::Free | LeaseState::Stale => self.finish(Step::Compile { leased: true }),
                LeaseState::Live if armed(Canary::FlightIgnoresBusy) => self.finish(Step::Compile { leased: true }),
                LeaseState::Live => self.held(mono_ms),
                LeaseState::Broken => self.broken(mono_ms),
            },
            Seen::Probed(probe) => match classify(&probe, wall_ms) {
                LeaseState::Free | LeaseState::Stale => Step::Lookup,
                LeaseState::Live => self.poll(mono_ms),
                LeaseState::Broken => self.broken(mono_ms),
            },
            Seen::Matched if armed(Canary::FlightRecompilesCoalesced) => Step::Acquire,
            Seen::Matched => self.finish(Step::Restore),
            Seen::Missed if armed(Canary::FlightRestoresOtherManifest) => self.finish(Step::Restore),
            Seen::Missed => Step::Acquire,
        };
        if let Step::Wait { millis } = step {
            assert!(millis <= LEASE_POLL_MILLISECONDS_MAX);
        }
        step
    }
}

pub fn lease_key(pre_key: &Digest, sources: &[(String, u128)]) -> Digest {
    if sources.is_empty() {
        return *pre_key;
    }
    let mut sorted: Vec<&(String, u128)> = sources.iter().collect();
    sorted.sort();
    let mut hasher = Sha256::new();
    hasher.field("pre-key", &pre_key.0);
    for (path, hash) in sorted {
        hasher.field("path", path.as_bytes());
        hasher.field("tokens", &hash.to_le_bytes());
    }
    hasher.finish()
}
