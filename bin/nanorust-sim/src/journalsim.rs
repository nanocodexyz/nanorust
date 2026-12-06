use crate::{Stats, Violation};
use nanorust::journal::{Stamp, View, encode};
use nanorust::sha256::digest;
use nanorust_sim_core::{Check, Prng};

pub const ENTRIES_MAX: u64 = 64;

fn violation(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn stamp(prng: &mut Prng) -> Stamp {
    if prng.chance(100) {
        return Stamp::ABSENT;
    }
    Stamp {
        size: prng.below(1 << 30),
        mtime: prng.next_u64() as i64 >> 2,
        ctime: prng.next_u64() as i64 >> 2,
        inode: prng.next_u64(),
    }
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x6a6f_7572);
    let count = prng.below(ENTRIES_MAX + 1) as usize;
    let mut entries: Vec<(String, Stamp)> = (0..count)
        .map(|index| (format!("/w/src/f{index:04}-{}.rs", prng.below(1000)), stamp(&mut prng)))
        .collect();
    entries.sort_by(|left, right| left.0.cmp(&right.0));
    entries.dedup_by(|left, right| left.0 == right.0);
    let environment = digest(&seed.to_le_bytes());
    let bytes = encode(&environment, &entries);
    let Some(view) = View::open(&bytes) else {
        return Err(violation(
            "JournalUnreadable",
            seed,
            format!("a journal of {} entries does not open", entries.len()),
        ));
    };
    if view.environment != environment || view.len() != entries.len() {
        return Err(violation(
            "JournalHeader",
            seed,
            "environment or count differs after a round trip".to_string(),
        ));
    }
    for (index, (path, recorded)) in entries.iter().enumerate() {
        if view.path(index) != path.as_bytes() || view.stamp(index) != *recorded {
            return Err(violation(
                "JournalRoundTrip",
                seed,
                format!("entry {index} ({path}) reads back differently"),
            ));
        }
        if !view.stamp(index).unchanged(*recorded) {
            return Err(violation(
                "JournalFlagsSame",
                seed,
                format!("{path}: an equal stamp counts as changed"),
            ));
        }
        let mut changed = *recorded;
        match prng.below(4) {
            0 => changed.size = changed.size.wrapping_add(1),
            1 => changed.mtime = changed.mtime.wrapping_add(1),
            2 => changed.ctime = changed.ctime.wrapping_add(1),
            _ => changed.inode = changed.inode.wrapping_add(1),
        }
        if view.stamp(index).unchanged(changed) {
            return Err(violation(
                "JournalMissesChange",
                seed,
                format!("{path}: {recorded:?} and {changed:?} count as unchanged"),
            ));
        }
        stats.keys += 1;
    }
    if !bytes.is_empty() && View::open(&bytes[..bytes.len() - 1]).is_some() {
        return Err(violation(
            "JournalTruncated",
            seed,
            "a journal missing its last byte still opens".to_string(),
        ));
    }
    Ok(())
}
