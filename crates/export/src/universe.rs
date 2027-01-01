use crate::read::{Record, RecordError};
use crate::schema::{self, NONE};
use crate::section::S;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Def {
    pub record: u32,
    pub def: u32,
}

pub struct Universe<'a> {
    pub records: Vec<Record<'a>>,
    crate_slots: Vec<(u64, u32)>,
    crate_mask: usize,
    by_name: Vec<(&'a str, u32)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UniverseError {
    Record(usize, RecordError),
    Duplicate(u64),
}

impl<'a> Universe<'a> {
    pub fn new(blobs: &[&'a [u8]]) -> Result<Universe<'a>, UniverseError> {
        Universe::build(blobs, Record::parse)
    }

    pub fn open(blobs: &[&'a [u8]]) -> Result<Universe<'a>, UniverseError> {
        Universe::build(blobs, Record::open)
    }

    pub fn from_records(records: Vec<Record<'a>>) -> Result<Universe<'a>, UniverseError> {
        let mut by_crate: Vec<(u64, u32)> = records
            .iter()
            .enumerate()
            .filter(|(_, record)| {
                record.rows(S::ChildName) > 0 || record.rows(S::LangName) > 0 || record.rows(S::ImplDef) > 0 || record.rows(S::MirDef) > 0
            })
            .map(|(at, record)| (record.stable_crate_id(), at as u32))
            .collect();
        by_crate.sort_unstable();
        let cap = (by_crate.len().saturating_mul(2).max(16)).next_power_of_two();
        let crate_mask = cap - 1;
        let mut crate_slots = vec![(0u64, NONE); cap];
        for &(cid, idx) in &by_crate {
            let mut slot = ((cid.wrapping_mul(0x517c_c1b7_2722_0a95)) as usize) & crate_mask;
            while crate_slots[slot].1 != NONE {
                slot = (slot + 1) & crate_mask;
            }
            crate_slots[slot] = (cid, idx);
        }
        let mut by_name: Vec<(&'a str, u32)> = records.iter().enumerate().map(|(at, record)| (record.krate(), at as u32)).collect();
        by_name.sort_unstable_by(|a, b| a.0.cmp(b.0).then_with(|| a.1.cmp(&b.1)));
        Ok(Universe {
            records,
            crate_slots,
            crate_mask,
            by_name,
        })
    }

    fn build(blobs: &[&'a [u8]], parse: fn(&'a [u8]) -> Result<Record<'a>, RecordError>) -> Result<Universe<'a>, UniverseError> {
        let mut records = Vec::with_capacity(blobs.len());
        for (at, blob) in blobs.iter().enumerate() {
            records.push(parse(blob).map_err(|error| UniverseError::Record(at, error))?);
        }
        Universe::from_records(records)
    }

    #[inline(always)]
    fn probe_crate<T>(&self, stable_crate_id: u64, mut probe: impl FnMut(u32) -> Option<T>) -> Option<T> {
        let mut slot = ((stable_crate_id.wrapping_mul(0x517c_c1b7_2722_0a95)) as usize) & self.crate_mask;
        loop {
            let (cid, idx) = self.crate_slots[slot];
            if idx == NONE {
                return None;
            }
            if cid == stable_crate_id
                && let Some(hit) = probe(idx)
            {
                return Some(hit);
            }
            slot = (slot + 1) & self.crate_mask;
        }
    }

    #[inline]
    pub fn record_of_crate(&self, stable_crate_id: u64) -> Option<u32> {
        self.probe_crate(stable_crate_id, Some)
    }

    #[inline]
    pub fn find(&self, hash: u128) -> Option<Def> {
        self.probe_crate((hash >> 64) as u64, |record| {
            let rec = &self.records[record as usize];
            let def = rec.find_def(hash)?;
            (rec.def_flags(def) & schema::DEF_FOREIGN == 0).then_some(Def { record, def })
        })
    }

    #[inline]
    pub fn home(&self, at: Def) -> Def {
        let record = &self.records[at.record as usize];
        if record.def_flags(at.def) & schema::DEF_FOREIGN == 0 {
            return at;
        }
        self.find(record.def_hash(at.def)).unwrap_or(at)
    }

    #[inline]
    pub fn crate_root(&self, record: u32) -> Option<Def> {
        let r = &self.records[record as usize];
        let root = r.defs() > 0 && r.def_parent(0) == NONE && r.def_flags(0) & schema::DEF_FOREIGN == 0;
        root.then_some(Def { record, def: 0 })
    }

    pub fn inherent_assoc(&self, ty: Def, name: &str) -> Option<Def> {
        let ty = self.home(ty);
        let simple = self.records[ty.record as usize].def_hash(ty.def);
        for (at, record) in self.records.iter().enumerate() {
            for order in record.inherent_impls(simple) {
                let row = record.u32(S::ImplOrder, order) as usize;
                for assoc in record.list(record.u32(S::ImplAssoc, row)) {
                    if record.str(record.u32(S::AssocName, assoc as usize)) == name {
                        let def = record.u32(S::AssocDef, assoc as usize);
                        return Some(Def { record: at as u32, def });
                    }
                }
            }
        }
        None
    }

    #[inline]
    pub fn child(&self, module: Def, name: &str, namespaces: u8) -> Option<Def> {
        let module = self.home(module);
        let record = &self.records[module.record as usize];
        let row = record.child(module.def, name, namespaces)?;
        let res = record.u32(S::ChildRes, row);
        if res == NONE {
            return None;
        }
        Some(self.home(Def {
            record: module.record,
            def: res,
        }))
    }

    #[inline]
    fn record_by_name(&self, krate: &str) -> Option<u32> {
        let idx = self.by_name.partition_point(|pair| pair.0 < krate);
        self.by_name.get(idx).filter(|pair| pair.0 == krate).map(|pair| pair.1)
    }

    pub fn resolve(&self, path: &str) -> Option<Def> {
        let mut segments = path.split("::");
        let krate = segments.next()?;
        let record = self.record_by_name(krate)?;
        let mut current = self.crate_root(record)?;
        let namespaces = schema::CHILD_NS_TYPE | schema::CHILD_NS_VALUE | schema::CHILD_NS_MACRO;
        for segment in segments {
            current = match self.child(current, segment, namespaces) {
                Some(next) => next,
                None => self.inherent_assoc(current, segment)?,
            };
        }
        Some(current)
    }

    pub fn resolve_prim(&self, path: &str) -> Option<u8> {
        let mut segments = path.split("::");
        let krate = segments.next()?;
        let record = self.record_by_name(krate)?;
        let mut current = self.crate_root(record)?;
        let rest: Vec<&str> = segments.collect();
        let (&last, prefix) = rest.split_last()?;
        let namespaces = schema::CHILD_NS_TYPE | schema::CHILD_NS_VALUE | schema::CHILD_NS_MACRO;
        for &segment in prefix {
            current = self.child(current, segment, namespaces)?;
        }
        self.records[current.record as usize].child_prim(current.def, last)
    }
}
