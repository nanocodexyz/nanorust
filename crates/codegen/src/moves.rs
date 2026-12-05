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

pub fn resolve_parallel(pending: &mut Vec<Move>, scratch: PReg, out: &mut Vec<Move>) {
    pending.retain(|item| item.from != item.to);
    for (index, item) in pending.iter().enumerate() {
        assert!(
            item.to != Location::Reg(scratch),
            "the scratch register is never a move destination"
        );
        assert!(item.from != Location::Reg(scratch), "the scratch register is never a move source");
        for other in &pending[index + 1..] {
            assert!(other.to != item.to, "parallel move destinations are distinct");
        }
    }
    while !pending.is_empty() {
        let mut progressed = false;
        let mut index = 0;
        while index < pending.len() {
            let candidate = pending[index];
            let blocked = pending.iter().any(|other| other.from == candidate.to);
            if blocked {
                index += 1;
            } else {
                out.push(candidate);
                pending.swap_remove(index);
                progressed = true;
            }
        }
        if progressed {
            continue;
        }
        let first = pending[0];
        out.push(Move {
            from: first.to,
            to: Location::Reg(scratch),
        });
        for item in pending.iter_mut() {
            if item.from == first.to {
                item.from = Location::Reg(scratch);
            }
        }
    }
}
