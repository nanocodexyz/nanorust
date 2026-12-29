use crate::flight::LEASE_WAIT_MILLISECONDS_MAX;
use crate::sha256::Digest;
use nanorust_sim_core::{Canary, armed};
use std::collections::BTreeMap;

pub const MEET_TTL_MILLISECONDS_DEFAULT: u64 = 30_000;
pub const MEET_TTL_MILLISECONDS_MIN: u64 = 1_000;
pub const MEET_TTL_MILLISECONDS_MAX: u64 = 120_000;
pub const MEET_RENEW_MILLISECONDS: u64 = MEET_TTL_MILLISECONDS_DEFAULT / 3;
pub const MEET_HOLD_MILLISECONDS_MAX: u64 = 30 * 60 * 1000;
pub const MEET_POLL_MILLISECONDS_MIN: u64 = 20;
pub const MEET_POLL_MILLISECONDS_MAX: u64 = 250;
pub const MEET_WAIT_MILLISECONDS_MAX: u64 = LEASE_WAIT_MILLISECONDS_MAX;
pub const MEET_POLLS_MAX: u64 = MEET_WAIT_MILLISECONDS_MAX / MEET_POLL_MILLISECONDS_MAX + 16;
pub const MEET_STEPS_MAX: u64 = MEET_POLLS_MAX + 8;
pub const MEET_LEASES_MAX: usize = 1 << 16;
pub const MEET_ASK_BYTES_MAX: usize = 128;
pub const MEET_PREFIX: &str = "/v1/lease/";

const _: () = assert!(MEET_RENEW_MILLISECONDS * 2 < MEET_TTL_MILLISECONDS_DEFAULT);
const _: () = assert!(MEET_TTL_MILLISECONDS_MIN <= MEET_TTL_MILLISECONDS_DEFAULT);
const _: () = assert!(MEET_TTL_MILLISECONDS_DEFAULT <= MEET_TTL_MILLISECONDS_MAX);
const _: () = assert!(MEET_POLL_MILLISECONDS_MIN <= MEET_POLL_MILLISECONDS_MAX);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Verb {
    Claim,
    Renew,
    Release,
}

impl Verb {
    pub const ALL: [Verb; 3] = [Verb::Claim, Verb::Renew, Verb::Release];

    pub fn name(self) -> &'static str {
        match self {
            Verb::Claim => "claim",
            Verb::Renew => "renew",
            Verb::Release => "release",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ask {
    pub verb: Verb,
    pub holder: u128,
    pub ttl_ms: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AskError {
    TooLong(usize),
    Verb,
    Field(&'static str),
}

impl std::fmt::Display for AskError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            AskError::TooLong(bytes) => write!(formatter, "lease request of {bytes} bytes is over {MEET_ASK_BYTES_MAX}"),
            AskError::Verb => write!(formatter, "lease request names no claim, renew or release"),
            AskError::Field(name) => write!(formatter, "lease request has no valid {name}"),
        }
    }
}

impl Ask {
    pub fn encode(&self) -> String {
        assert!(self.holder != 0);
        format!("{} {:032x} {}\n", self.verb.name(), self.holder, self.ttl_ms)
    }

    pub fn decode(bytes: &[u8]) -> Result<Ask, AskError> {
        if bytes.len() > MEET_ASK_BYTES_MAX {
            return Err(AskError::TooLong(bytes.len()));
        }
        let text = std::str::from_utf8(bytes).map_err(|_| AskError::Verb)?;
        let line = text.strip_suffix('\n').unwrap_or(text);
        let mut fields = line.split(' ');
        let verb = fields
            .next()
            .and_then(|name| Verb::ALL.into_iter().find(|verb| verb.name() == name))
            .ok_or(AskError::Verb)?;
        let holder = fields
            .next()
            .filter(|field| field.len() == 32)
            .and_then(|field| u128::from_str_radix(field, 16).ok())
            .filter(|holder| *holder != 0)
            .ok_or(AskError::Field("holder"))?;
        let ttl_ms = fields
            .next()
            .and_then(|field| field.parse::<u64>().ok())
            .ok_or(AskError::Field("ttl"))?;
        if fields.next().is_some() {
            return Err(AskError::Field("end"));
        }
        Ok(Ask { verb, holder, ttl_ms })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Granted { ttl_ms: u64 },
    Held { retry_ms: u64 },
    Released,
    Lost,
    Full,
}

impl Answer {
    pub fn status(self) -> u16 {
        match self {
            Answer::Granted { .. } | Answer::Released => 200,
            Answer::Held { .. } => 409,
            Answer::Lost => 410,
            Answer::Full => 503,
        }
    }

    pub fn encode(self) -> String {
        match self {
            Answer::Granted { ttl_ms } => format!("granted {ttl_ms}\n"),
            Answer::Held { retry_ms } => format!("held {retry_ms}\n"),
            Answer::Released => "released\n".to_string(),
            Answer::Lost => "lost\n".to_string(),
            Answer::Full => "full\n".to_string(),
        }
    }

    pub fn decode(status: u16, body: &[u8]) -> Option<Answer> {
        if body.len() > MEET_ASK_BYTES_MAX {
            return None;
        }
        let text = std::str::from_utf8(body).ok()?;
        let mut fields = text.trim_end().split(' ');
        let name = fields.next()?;
        let number = fields.next().map(str::parse::<u64>);
        if fields.next().is_some() {
            return None;
        }
        let answer = match (name, number) {
            ("granted", Some(Ok(ttl_ms))) => Answer::Granted { ttl_ms },
            ("held", Some(Ok(retry_ms))) => Answer::Held { retry_ms },
            ("released", None) => Answer::Released,
            ("lost", None) => Answer::Lost,
            ("full", None) => Answer::Full,
            _ => return None,
        };
        (answer.status() == status).then_some(answer)
    }
}

pub fn path(pre_key: &Digest, key: &Digest) -> String {
    format!("{MEET_PREFIX}{}/{}", pre_key.hex(), key.hex())
}

pub fn parse_path(path: &str) -> Option<(Digest, Digest)> {
    let rest = path.strip_prefix(MEET_PREFIX)?;
    let (pre_key, key) = rest.split_once('/')?;
    Some((Digest::from_hex(pre_key)?, Digest::from_hex(key)?))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry {
    holder: u128,
    ttl_ms: u64,
    expires_ms: u64,
    touched_ms: u64,
    held_ms: u64,
}

#[derive(Debug, Default)]
pub struct Table {
    entries: BTreeMap<Digest, Entry>,
}

impl Table {
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn remaining(entry: &Entry, now_ms: u64) -> u64 {
        if armed(Canary::MeetLeaseNeverExpires) {
            return entry.ttl_ms;
        }
        entry.expires_ms.saturating_sub(now_ms).min(entry.ttl_ms)
    }

    fn live(&mut self, key: &Digest, now_ms: u64) -> Option<Entry> {
        let entry = self.entries.get_mut(key)?;
        let left_ms = Table::remaining(entry, now_ms);
        if left_ms == 0 {
            self.entries.remove(key);
            return None;
        }
        let interval_ms = now_ms.saturating_sub(entry.touched_ms).min(entry.ttl_ms);
        entry.held_ms = entry.held_ms.saturating_add(interval_ms);
        entry.touched_ms = now_ms;
        entry.expires_ms = now_ms.saturating_add(left_ms);
        Some(*entry)
    }

    fn room(&mut self, now_ms: u64) -> bool {
        if self.entries.len() < MEET_LEASES_MAX {
            return true;
        }
        self.entries.retain(|_, entry| Table::remaining(entry, now_ms) > 0);
        self.entries.len() < MEET_LEASES_MAX
    }

    fn grant(&mut self, key: &Digest, holder: u128, ttl_ms: u64, held_ms: u64, now_ms: u64) -> Answer {
        self.entries.insert(
            *key,
            Entry {
                holder,
                ttl_ms,
                expires_ms: now_ms.saturating_add(ttl_ms),
                touched_ms: now_ms,
                held_ms,
            },
        );
        assert!(self.entries.len() <= MEET_LEASES_MAX);
        Answer::Granted { ttl_ms }
    }

    pub fn decide(&mut self, key: &Digest, ask: &Ask, now_ms: u64) -> Answer {
        assert!(ask.holder != 0, "a lease holder is never 0");
        let ttl_ms = ask.ttl_ms.clamp(MEET_TTL_MILLISECONDS_MIN, MEET_TTL_MILLISECONDS_MAX);
        let live = self.live(key, now_ms);
        let answer = match (ask.verb, live) {
            (Verb::Release, Some(entry)) if entry.holder == ask.holder => {
                self.entries.remove(key);
                Answer::Released
            }
            (Verb::Release, _) => Answer::Released,
            (Verb::Renew, None) if !armed(Canary::MeetRenewRecreatesLease) => Answer::Lost,
            (Verb::Claim | Verb::Renew, Some(entry)) if entry.holder != ask.holder && !armed(Canary::MeetTwoLiveHolders) => {
                match ask.verb {
                    Verb::Claim => Answer::Held {
                        retry_ms: Table::remaining(&entry, now_ms).clamp(MEET_POLL_MILLISECONDS_MIN, MEET_POLL_MILLISECONDS_MAX),
                    },
                    _ => Answer::Lost,
                }
            }
            (Verb::Claim | Verb::Renew, Some(entry)) if entry.holder == ask.holder => {
                if entry.held_ms >= MEET_HOLD_MILLISECONDS_MAX {
                    Answer::Lost
                } else {
                    self.grant(key, ask.holder, ttl_ms, entry.held_ms, now_ms)
                }
            }
            (Verb::Claim | Verb::Renew, _) => {
                if self.room(now_ms) {
                    self.grant(key, ask.holder, ttl_ms, 0, now_ms)
                } else {
                    Answer::Full
                }
            }
        };
        if let Answer::Granted { ttl_ms } = answer {
            assert!((MEET_TTL_MILLISECONDS_MIN..=MEET_TTL_MILLISECONDS_MAX).contains(&ttl_ms));
        }
        answer
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seen {
    Start,
    Granted,
    Held { retry_ms: u64 },
    Unavailable,
    Matched,
    Missed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Claim,
    Wait { millis: u64 },
    Lookup,
    Restore,
    Compile { leased: bool },
}

#[derive(Clone, Debug)]
pub struct Meet {
    may_wait: bool,
    fresh: bool,
    started_ms: u64,
    waited_ms: u64,
    backoff_ms: u64,
    polls: u64,
    steps: u64,
    granted: bool,
    finished: bool,
}

impl Meet {
    pub fn new(may_wait: bool, fresh: bool, mono_ms: u64) -> Meet {
        Meet {
            may_wait,
            fresh,
            started_ms: mono_ms,
            waited_ms: 0,
            backoff_ms: MEET_POLL_MILLISECONDS_MIN,
            polls: 0,
            steps: 0,
            granted: false,
            finished: false,
        }
    }

    pub fn waited_ms(&self) -> u64 {
        self.waited_ms
    }

    pub fn polls(&self) -> u64 {
        self.polls
    }

    pub fn granted(&self) -> bool {
        self.granted
    }

    fn remaining_ms(&self, mono_ms: u64) -> u64 {
        let elapsed_ms = mono_ms.saturating_sub(self.started_ms).max(self.waited_ms);
        MEET_WAIT_MILLISECONDS_MAX.saturating_sub(elapsed_ms)
    }

    fn finish(&mut self, step: Step) -> Step {
        assert!(matches!(step, Step::Restore | Step::Compile { .. }));
        self.finished = true;
        step
    }

    fn held(&mut self, retry_ms: u64, mono_ms: u64) -> Step {
        if !self.may_wait {
            return self.finish(Step::Compile { leased: false });
        }
        let remaining_ms = if armed(Canary::MeetWaitsUnbounded) {
            MEET_POLL_MILLISECONDS_MAX
        } else {
            self.remaining_ms(mono_ms)
        };
        if remaining_ms == 0 || self.polls >= MEET_POLLS_MAX {
            return self.finish(Step::Compile { leased: false });
        }
        let jitter_ms = if self.backoff_ms >= 8 {
            let quarter = self.backoff_ms / 4;
            let hash = mono_ms.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 58;
            hash.min(quarter)
        } else {
            0
        };
        let millis = (self.backoff_ms + jitter_ms)
            .min(retry_ms.max(MEET_POLL_MILLISECONDS_MIN))
            .min(MEET_POLL_MILLISECONDS_MAX)
            .min(remaining_ms);
        assert!(millis > 0);
        self.backoff_ms = (self.backoff_ms * 2).min(MEET_POLL_MILLISECONDS_MAX);
        self.polls += 1;
        self.waited_ms += millis;
        self.fresh = false;
        Step::Wait { millis }
    }

    pub fn next(&mut self, seen: Seen, mono_ms: u64) -> Step {
        assert!(!self.finished, "a finished meet takes no step");
        self.steps += 1;
        assert!(self.steps <= MEET_STEPS_MAX, "meet past {MEET_STEPS_MAX} steps");
        let step = match seen {
            Seen::Start => Step::Claim,
            Seen::Unavailable => {
                let leased = self.granted;
                self.finish(Step::Compile { leased })
            }
            Seen::Granted => {
                self.granted = true;
                if self.fresh {
                    self.finish(Step::Compile { leased: true })
                } else {
                    Step::Lookup
                }
            }
            Seen::Held { retry_ms } => {
                assert!(!self.granted, "a granted meet is never held");
                self.held(retry_ms, mono_ms)
            }
            Seen::Matched if armed(Canary::MeetRecompilesUploaded) => {
                let leased = self.granted;
                self.finish(Step::Compile { leased })
            }
            Seen::Matched => self.finish(Step::Restore),
            Seen::Missed => {
                let leased = self.granted && armed(Canary::MeetSerializesMisses);
                self.finish(Step::Compile { leased })
            }
        };
        if let Step::Wait { millis } = step {
            assert!(millis <= MEET_POLL_MILLISECONDS_MAX);
        }
        step
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Finish {
    Upload,
    Release,
}

pub fn finishing() -> [Finish; 2] {
    if armed(Canary::MeetReleasesBeforeUpload) {
        return [Finish::Release, Finish::Upload];
    }
    [Finish::Upload, Finish::Release]
}
