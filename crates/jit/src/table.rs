const FX_K: u64 = 0x517c_c1b7_2722_0a95;
const AVALANCHE: u64 = 0xff51_afd7_ed55_8ccd;
const SWAR_LO: u64 = 0x0101_0101_0101_0101;
const SWAR_HI: u64 = 0x8080_8080_8080_8080;

#[inline]
pub(crate) fn fx_hash_bytes(bytes: &[u8]) -> u64 {
    let mut h = bytes.len() as u64;
    let mut i = 0usize;
    let n = bytes.len();
    while i + 8 <= n {
        let word = u64::from_le_bytes([
            bytes[i],
            bytes[i + 1],
            bytes[i + 2],
            bytes[i + 3],
            bytes[i + 4],
            bytes[i + 5],
            bytes[i + 6],
            bytes[i + 7],
        ]);
        h = (h.rotate_left(5) ^ word).wrapping_mul(FX_K);
        i += 8;
    }
    if i + 4 <= n {
        let word = u32::from_le_bytes([bytes[i], bytes[i + 1], bytes[i + 2], bytes[i + 3]]) as u64;
        h = (h.rotate_left(5) ^ word).wrapping_mul(FX_K);
        i += 4;
    }
    if i + 2 <= n {
        let word = u16::from_le_bytes([bytes[i], bytes[i + 1]]) as u64;
        h = (h.rotate_left(5) ^ word).wrapping_mul(FX_K);
        i += 2;
    }
    if i < n {
        h = (h.rotate_left(5) ^ u64::from(bytes[i])).wrapping_mul(FX_K);
    }
    h ^= h >> 33;
    h = h.wrapping_mul(AVALANCHE);
    h ^= h >> 33;
    if h == 0 { 1 } else { h }
}

#[inline]
pub(crate) fn fx_hash_u64(v: u64) -> u64 {
    let mut h = v.wrapping_mul(FX_K);
    h ^= h >> 33;
    h = h.wrapping_mul(AVALANCHE);
    h ^= h >> 33;
    if h == 0 { 1 } else { h }
}

#[inline]
pub(crate) fn find_nul(bytes: &[u8]) -> Option<usize> {
    let n = bytes.len();
    let mut i = 0usize;
    while i + 8 <= n {
        let w = u64::from_le_bytes([
            bytes[i],
            bytes[i + 1],
            bytes[i + 2],
            bytes[i + 3],
            bytes[i + 4],
            bytes[i + 5],
            bytes[i + 6],
            bytes[i + 7],
        ]);
        let hit = w.wrapping_sub(SWAR_LO) & !w & SWAR_HI;
        if hit != 0 {
            return Some(i + ((hit.trailing_zeros() as usize) >> 3));
        }
        i += 8;
    }
    while i < n {
        if bytes[i] == 0 {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[inline]
pub(crate) fn read_cstr_ascii_fast(bytes: &[u8]) -> Option<Result<&str, ()>> {
    let n = bytes.len();
    let mut i = 0usize;
    let mut non_ascii = 0u64;
    while i + 8 <= n {
        let w = u64::from_le_bytes([
            bytes[i],
            bytes[i + 1],
            bytes[i + 2],
            bytes[i + 3],
            bytes[i + 4],
            bytes[i + 5],
            bytes[i + 6],
            bytes[i + 7],
        ]);
        let hit = w.wrapping_sub(SWAR_LO) & !w & SWAR_HI;
        if hit != 0 {
            let sub = (hit.trailing_zeros() as usize) >> 3;
            let end = i + sub;
            let mut tail_hi = non_ascii;
            for &b in &bytes[i..end] {
                tail_hi |= u64::from(b & 0x80);
            }
            if tail_hi == 0 {
                return Some(Ok(unsafe { std::str::from_utf8_unchecked(&bytes[..end]) }));
            }
            return Some(std::str::from_utf8(&bytes[..end]).map_err(|_| ()));
        }
        non_ascii |= w & SWAR_HI;
        i += 8;
    }
    while i < n {
        let b = bytes[i];
        if b == 0 {
            if non_ascii == 0 {
                return Some(Ok(unsafe { std::str::from_utf8_unchecked(&bytes[..i]) }));
            }
            return Some(std::str::from_utf8(&bytes[..i]).map_err(|_| ()));
        }
        non_ascii |= u64::from(b & 0x80);
        i += 1;
    }
    None
}

pub(crate) struct StrMap<'a, V> {
    pub(crate) slots: Vec<u64>,
    pub(crate) entries: Vec<(u64, &'a str, V)>,
}

impl<'a, V> StrMap<'a, V> {
    pub(crate) fn new() -> Self {
        Self {
            slots: Vec::new(),
            entries: Vec::new(),
        }
    }

    pub(crate) fn with_capacity(cap: usize) -> Self {
        if cap == 0 {
            return Self::new();
        }
        let slot_cap = (cap.saturating_mul(3) / 2 + 1).next_power_of_two().max(16);
        Self {
            slots: vec![0; slot_cap],
            entries: Vec::with_capacity(cap),
        }
    }

    #[inline]
    fn grow_if_needed(&mut self) {
        if (self.entries.len() + 1) * 3 <= self.slots.len() * 2 {
            return;
        }
        let new_cap = (self.slots.len() * 2).max(16);
        let mask = new_cap - 1;
        let mut new_slots = vec![0u64; new_cap];
        for (idx, &(hash, _, _)) in self.entries.iter().enumerate() {
            let tag = hash & 0xffff_ffff_0000_0000;
            let mut pos = (hash as usize) & mask;
            while new_slots[pos] != 0 {
                pos = (pos + 1) & mask;
            }
            new_slots[pos] = tag | (idx as u64 + 1);
        }
        self.slots = new_slots;
    }

    #[inline]
    pub(crate) fn get(&self, key: &str) -> Option<&V> {
        if self.slots.is_empty() {
            return None;
        }
        let hash = fx_hash_bytes(key.as_bytes());
        let tag = hash & 0xffff_ffff_0000_0000;
        let mask = self.slots.len() - 1;
        let mut pos = (hash as usize) & mask;
        loop {
            let slot = self.slots[pos];
            if slot == 0 {
                return None;
            }
            if (slot & 0xffff_ffff_0000_0000) == tag {
                let idx = (slot as u32 - 1) as usize;
                let entry = &self.entries[idx];
                if entry.1 == key {
                    return Some(&entry.2);
                }
            }
            pos = (pos + 1) & mask;
        }
    }

    #[inline]
    pub(crate) fn insert(&mut self, key: &'a str, val: V) -> Option<V> {
        self.grow_if_needed();
        let hash = fx_hash_bytes(key.as_bytes());
        let tag = hash & 0xffff_ffff_0000_0000;
        let mask = self.slots.len() - 1;
        let mut pos = (hash as usize) & mask;
        loop {
            let slot = self.slots[pos];
            if slot == 0 {
                let idx = self.entries.len();
                self.entries.push((hash, key, val));
                self.slots[pos] = tag | (idx as u64 + 1);
                return None;
            }
            if (slot & 0xffff_ffff_0000_0000) == tag {
                let idx = (slot as u32 - 1) as usize;
                if self.entries[idx].1 == key {
                    let old = std::mem::replace(&mut self.entries[idx].2, val);
                    return Some(old);
                }
            }
            pos = (pos + 1) & mask;
        }
    }

    #[inline]
    pub(crate) fn iter(&self) -> impl Iterator<Item = (&'a str, &V)> {
        self.entries.iter().map(|&(_, k, ref v)| (k, v))
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }
}

pub(crate) struct StrSet<'a> {
    slots: Vec<u64>,
    entries: Vec<(u64, &'a str)>,
}

impl<'a> StrSet<'a> {
    pub(crate) fn new() -> Self {
        Self {
            slots: Vec::new(),
            entries: Vec::new(),
        }
    }

    #[inline]
    fn grow_if_needed(&mut self) {
        if (self.entries.len() + 1) * 3 <= self.slots.len() * 2 {
            return;
        }
        let new_cap = (self.slots.len() * 2).max(16);
        let mask = new_cap - 1;
        let mut new_slots = vec![0u64; new_cap];
        for (idx, &(hash, _)) in self.entries.iter().enumerate() {
            let tag = hash & 0xffff_ffff_0000_0000;
            let mut pos = (hash as usize) & mask;
            while new_slots[pos] != 0 {
                pos = (pos + 1) & mask;
            }
            new_slots[pos] = tag | (idx as u64 + 1);
        }
        self.slots = new_slots;
    }

    #[inline]
    pub(crate) fn contains(&self, key: &str) -> bool {
        if self.slots.is_empty() {
            return false;
        }
        let hash = fx_hash_bytes(key.as_bytes());
        let tag = hash & 0xffff_ffff_0000_0000;
        let mask = self.slots.len() - 1;
        let mut pos = (hash as usize) & mask;
        loop {
            let slot = self.slots[pos];
            if slot == 0 {
                return false;
            }
            if (slot & 0xffff_ffff_0000_0000) == tag {
                let idx = (slot as u32 - 1) as usize;
                if self.entries[idx].1 == key {
                    return true;
                }
            }
            pos = (pos + 1) & mask;
        }
    }

    #[inline]
    pub(crate) fn insert(&mut self, key: &'a str) -> bool {
        self.grow_if_needed();
        let hash = fx_hash_bytes(key.as_bytes());
        let tag = hash & 0xffff_ffff_0000_0000;
        let mask = self.slots.len() - 1;
        let mut pos = (hash as usize) & mask;
        loop {
            let slot = self.slots[pos];
            if slot == 0 {
                let idx = self.entries.len();
                self.entries.push((hash, key));
                self.slots[pos] = tag | (idx as u64 + 1);
                return true;
            }
            if (slot & 0xffff_ffff_0000_0000) == tag {
                let idx = (slot as u32 - 1) as usize;
                if self.entries[idx].1 == key {
                    return false;
                }
            }
            pos = (pos + 1) & mask;
        }
    }
}

pub(crate) struct IntMap<V> {
    slots: Vec<u32>,
    entries: Vec<(u64, V)>,
}

impl<V> IntMap<V> {
    pub(crate) fn new() -> Self {
        Self {
            slots: Vec::new(),
            entries: Vec::new(),
        }
    }

    pub(crate) fn clear(&mut self) {
        if !self.entries.is_empty() {
            self.entries.clear();
            self.slots.fill(u32::MAX);
        }
    }

    #[inline]
    fn grow_if_needed(&mut self) {
        if (self.entries.len() + 1) * 3 <= self.slots.len() * 2 {
            return;
        }
        let new_cap = (self.slots.len() * 2).max(16);
        let mask = new_cap - 1;
        let mut new_slots = vec![u32::MAX; new_cap];
        for (idx, &(key, _)) in self.entries.iter().enumerate() {
            let mut pos = (fx_hash_u64(key) as usize) & mask;
            while new_slots[pos] != u32::MAX {
                pos = (pos + 1) & mask;
            }
            new_slots[pos] = idx as u32;
        }
        self.slots = new_slots;
    }

    #[inline]
    pub(crate) fn get(&self, key: u64) -> Option<&V> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut pos = (fx_hash_u64(key) as usize) & mask;
        loop {
            let slot = self.slots[pos];
            if slot == u32::MAX {
                return None;
            }
            let entry = &self.entries[slot as usize];
            if entry.0 == key {
                return Some(&entry.1);
            }
            pos = (pos + 1) & mask;
        }
    }

    #[inline]
    pub(crate) fn insert(&mut self, key: u64, val: V) -> Option<V> {
        self.grow_if_needed();
        let mask = self.slots.len() - 1;
        let mut pos = (fx_hash_u64(key) as usize) & mask;
        loop {
            let slot = self.slots[pos];
            if slot == u32::MAX {
                let idx = self.entries.len();
                self.entries.push((key, val));
                self.slots[pos] = idx as u32;
                return None;
            }
            if self.entries[slot as usize].0 == key {
                let old = std::mem::replace(&mut self.entries[slot as usize].1, val);
                return Some(old);
            }
            pos = (pos + 1) & mask;
        }
    }
}

pub(crate) struct OwnedSymTable<V> {
    names: String,
    slots: Vec<u64>,
    entries: Vec<(u64, u32, u32, V)>,
}

impl<V> OwnedSymTable<V> {
    pub(crate) fn with_capacity(entry_cap: usize, name_bytes_cap: usize) -> Self {
        let slot_cap = if entry_cap == 0 {
            0
        } else {
            (entry_cap.saturating_mul(3) / 2 + 1).next_power_of_two().max(16)
        };
        Self {
            names: String::with_capacity(name_bytes_cap),
            slots: vec![0; slot_cap],
            entries: Vec::with_capacity(entry_cap),
        }
    }

    #[inline]
    fn grow_if_needed(&mut self) {
        if (self.entries.len() + 1) * 3 <= self.slots.len() * 2 {
            return;
        }
        let new_cap = (self.slots.len() * 2).max(16);
        let mask = new_cap - 1;
        let mut new_slots = vec![0u64; new_cap];
        for (idx, &(hash, _, _, _)) in self.entries.iter().enumerate() {
            let tag = hash & 0xffff_ffff_0000_0000;
            let mut pos = (hash as usize) & mask;
            while new_slots[pos] != 0 {
                pos = (pos + 1) & mask;
            }
            new_slots[pos] = tag | (idx as u64 + 1);
        }
        self.slots = new_slots;
    }

    #[inline]
    pub(crate) fn get(&self, key: &str) -> Option<&V> {
        if self.slots.is_empty() {
            return None;
        }
        let hash = fx_hash_bytes(key.as_bytes());
        let tag = hash & 0xffff_ffff_0000_0000;
        let mask = self.slots.len() - 1;
        let mut pos = (hash as usize) & mask;
        loop {
            let slot = self.slots[pos];
            if slot == 0 {
                return None;
            }
            if (slot & 0xffff_ffff_0000_0000) == tag {
                let idx = (slot as u32 - 1) as usize;
                let entry = &self.entries[idx];
                let start = entry.1 as usize;
                let end = start + entry.2 as usize;
                if &self.names[start..end] == key {
                    return Some(&entry.3);
                }
            }
            pos = (pos + 1) & mask;
        }
    }

    #[allow(dead_code)]
    #[inline]
    pub(crate) fn get_mut(&mut self, key: &str) -> Option<&mut V> {
        if self.slots.is_empty() {
            return None;
        }
        let hash = fx_hash_bytes(key.as_bytes());
        let tag = hash & 0xffff_ffff_0000_0000;
        let mask = self.slots.len() - 1;
        let mut pos = (hash as usize) & mask;
        loop {
            let slot = self.slots[pos];
            if slot == 0 {
                return None;
            }
            if (slot & 0xffff_ffff_0000_0000) == tag {
                let idx = (slot as u32 - 1) as usize;
                let entry = &self.entries[idx];
                let start = entry.1 as usize;
                let end = start + entry.2 as usize;
                if &self.names[start..end] == key {
                    return Some(&mut self.entries[idx].3);
                }
            }
            pos = (pos + 1) & mask;
        }
    }

    #[inline]
    pub(crate) fn contains_key(&self, key: &str) -> bool {
        self.get(key).is_some()
    }

    #[inline]
    pub(crate) fn insert(&mut self, key: &str, val: V) -> Option<V> {
        self.grow_if_needed();
        let hash = fx_hash_bytes(key.as_bytes());
        let tag = hash & 0xffff_ffff_0000_0000;
        let mask = self.slots.len() - 1;
        let mut pos = (hash as usize) & mask;
        loop {
            let slot = self.slots[pos];
            if slot == 0 {
                let start = self.names.len() as u32;
                let len = key.len() as u32;
                self.names.push_str(key);
                let idx = self.entries.len();
                self.entries.push((hash, start, len, val));
                self.slots[pos] = tag | (idx as u64 + 1);
                return None;
            }
            if (slot & 0xffff_ffff_0000_0000) == tag {
                let idx = (slot as u32 - 1) as usize;
                let entry = &self.entries[idx];
                let start = entry.1 as usize;
                let end = start + entry.2 as usize;
                if &self.names[start..end] == key {
                    let old = std::mem::replace(&mut self.entries[idx].3, val);
                    return Some(old);
                }
            }
            pos = (pos + 1) & mask;
        }
    }

    #[inline]
    pub(crate) fn iter(&self) -> OwnedSymIter<'_, V> {
        OwnedSymIter {
            names: &self.names,
            entries: &self.entries,
            idx: 0,
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }
}

pub(crate) struct OwnedSymIter<'a, V> {
    names: &'a str,
    entries: &'a [(u64, u32, u32, V)],
    idx: usize,
}

impl<'a, V> Iterator for OwnedSymIter<'a, V> {
    type Item = (&'a str, &'a V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        let entry = self.entries.get(self.idx)?;
        self.idx += 1;
        let s = entry.1 as usize;
        Some((&self.names[s..s + entry.2 as usize], &entry.3))
    }
}
