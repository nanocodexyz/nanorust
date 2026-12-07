use crate::reg::PReg;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Location {
    Reg(PReg),
    Slot(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Move {
    pub from: Location,
    pub to: Location,
}

pub fn resolve_parallel(pending: &mut Vec<Move>, scratch: Location, out: &mut Vec<Move>) {
    resolve_parallel_lazy(pending, |_| scratch, out);
}

pub fn resolve_parallel_lazy<F: FnOnce(&[Move]) -> Location>(pending: &mut Vec<Move>, scratch: F, out: &mut Vec<Move>) -> Option<Location> {
    if pending.is_empty() {
        return None;
    }
    if pending.len() == 1 {
        let item = pending[0];
        pending.clear();
        if item.from != item.to {
            out.push(item);
        }
        return None;
    }
    pending.retain(|item| item.from != item.to);
    if pending.len() <= 1 {
        if let Some(item) = pending.pop() {
            out.push(item);
        }
        return None;
    }
    let mut scratch_fn = Some(scratch);
    let mut chosen_scratch: Option<Location> = None;
    while !pending.is_empty() {
        let ready = (0..pending.len()).find(|&index| {
            let target = pending[index].to;
            !pending.iter().any(|other| other.from == target)
        });
        if let Some(index) = ready {
            out.push(pending.remove(index));
            continue;
        }
        let s = match chosen_scratch {
            Some(loc) => loc,
            None => {
                let loc = scratch_fn.take().expect("scratch provider called once")(pending.as_slice());
                chosen_scratch = Some(loc);
                loc
            }
        };
        let saved = pending[0].from;
        out.push(Move { from: saved, to: s });
        for item in pending.iter_mut() {
            if item.from == saved {
                item.from = s;
            }
        }
    }
    chosen_scratch
}
