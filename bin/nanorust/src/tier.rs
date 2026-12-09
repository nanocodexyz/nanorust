use crate::remote::{Object, check_upload};
use crate::sha256::Digest;
use nanorust_sim_core::{Canary, armed};
use std::collections::BTreeMap;

pub const LOOKUP_FRESH_MS: u64 = 10_000;
pub const FRESH_KEYS_MAX: usize = 1 << 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Local,
    Fetch,
    Wait,
}

#[derive(Debug, Default)]
pub struct Flights {
    joined: BTreeMap<Object, u64>,
}

impl Flights {
    pub fn plan(&mut self, object: &Object, local: bool) -> Step {
        if local {
            return Step::Local;
        }
        if let Some(joined) = self.joined.get_mut(object)
            && !armed(Canary::TierSkipsCoalescing)
        {
            *joined += 1;
            return Step::Wait;
        }
        self.joined.entry(object.clone()).or_insert(0);
        Step::Fetch
    }

    pub fn finish(&mut self, object: &Object) -> u64 {
        let joined = self.joined.remove(object);
        assert!(
            joined.is_some() || armed(Canary::TierSkipsCoalescing),
            "a finished fetch was in flight"
        );
        joined.unwrap_or(0)
    }

    pub fn in_flight(&self, object: &Object) -> bool {
        self.joined.contains_key(object)
    }

    pub fn len(&self) -> usize {
        self.joined.len()
    }

    pub fn is_empty(&self) -> bool {
        self.joined.is_empty()
    }
}

pub fn admit(object: &Object, bytes: &[u8]) -> Result<(), String> {
    if armed(Canary::TierStoresUnchecked) {
        return Ok(());
    }
    check_upload(object, bytes)
}

#[derive(Debug, Default)]
pub struct Freshness {
    refreshed_ms: BTreeMap<Digest, u64>,
}

impl Freshness {
    pub fn fresh(&self, pre_key: &Digest, now_ms: u64) -> bool {
        self.refreshed_ms
            .get(pre_key)
            .is_some_and(|at| now_ms.saturating_sub(*at) < LOOKUP_FRESH_MS)
    }

    pub fn refreshed(&mut self, pre_key: &Digest, now_ms: u64) {
        if self.refreshed_ms.len() >= FRESH_KEYS_MAX {
            self.refreshed_ms.retain(|_, at| now_ms.saturating_sub(*at) < LOOKUP_FRESH_MS);
            if self.refreshed_ms.len() >= FRESH_KEYS_MAX {
                self.refreshed_ms.clear();
            }
        }
        self.refreshed_ms.insert(*pre_key, now_ms);
        assert!(self.refreshed_ms.len() <= FRESH_KEYS_MAX);
    }

    pub fn forget(&mut self, pre_key: &Digest) {
        self.refreshed_ms.remove(pre_key);
    }
}
