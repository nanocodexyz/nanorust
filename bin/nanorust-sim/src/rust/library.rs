use super::ast::{Expr, Int, Stmt, Ty};
use super::expr::Gen;

impl Gen {
    pub fn library_stmt(&mut self, out: &mut Vec<Stmt>) {
        match self.prng.weighted(&[3, 3, 3, 3, 3, 3, 2, 3, 3, 4]) {
            9 => self.concurrency(out),
            8 => self.seen_sets(out),
            0 => self.deque_heap(out),
            1 => self.sets(out),
            2 => self.vec_surgery(out),
            3 => self.strings(out),
            4 => self.raw_pointers(out),
            5 => self.unions(out),
            6 => self.peeking(out),
            _ => self.sort_search(out),
        }
    }

    fn int_vec(&mut self) -> (Int, Expr) {
        let int = self.int();
        let ty = Ty::Vec(Box::new(Ty::Int(int)));
        let value = self.expr(&ty, 2);
        (int, value)
    }

    fn deque_heap(&mut self, out: &mut Vec<Stmt>) {
        let (int, value) = self.int_vec();
        let t = int.name();
        let extra = self.expr(&Ty::u64(), 2);
        let template = format!(
            "{{ let v: Vec<{t}> = $0; let mut dq: std::collections::VecDeque<{t}> = v.iter().copied().collect(); dq.rotate_left(dq.len() / 2); if let Some(x) = dq.pop_front() {{ dq.push_back(x); }} dq.push_front(v.len() as {t}); let mut heap: std::collections::BinaryHeap<{t}> = dq.iter().copied().collect(); let mut drained = Vec::new(); while let Some(top) = heap.pop() {{ drained.push(top); if drained.len() > ($1 % 7) as usize {{ break; }} }} *h = mix(*h, g_fold(&drained, dq.iter().fold(0u64, |a, x| mix(a, x.hsh())))); }}"
        );
        out.push(Stmt::line(template, vec![value, extra]));
    }

    fn sets(&mut self, out: &mut Vec<Stmt>) {
        let (int, first) = self.int_vec();
        let t = int.name();
        let second = self.expr(&Ty::Vec(Box::new(Ty::Int(int))), 2);
        let template = format!(
            "{{ let a: std::collections::BTreeSet<{t}> = $0.into_iter().collect(); let b: std::collections::BTreeSet<{t}> = $1.into_iter().collect(); let u: Vec<{t}> = a.union(&b).copied().collect(); let i: Vec<{t}> = a.intersection(&b).copied().collect(); let d: Vec<{t}> = a.symmetric_difference(&b).copied().collect(); let hs: std::collections::HashSet<{t}, BuildHasherDefault<Fnv>> = u.iter().copied().collect(); let mut sorted: Vec<{t}> = hs.into_iter().collect(); sorted.sort(); *h = mix(*h, g_fold(&u, g_fold(&i, g_fold(&d, g_fold(&sorted, a.range(..).next_back().map_or(5, |x| x.hsh())))))); }}"
        );
        out.push(Stmt::line(template, vec![first, second]));
    }

    fn vec_surgery(&mut self, out: &mut Vec<Stmt>) {
        let (int, value) = self.int_vec();
        let t = int.name();
        let a = self.expr(&Ty::usize(), 2);
        let b = self.expr(&Ty::usize(), 2);
        let template = match self.prng.below(3) {
            0 => format!(
                "{{ let mut v: Vec<{t}> = $0; let n = v.len(); let lo = $1 % (n + 1); let hi = lo + ($2 % (n - lo + 1)); let removed: Vec<{t}> = v.splice(lo..hi, [lo as {t}, hi as {t}]).collect(); v.dedup_by_key(|x| *x % 3); v.retain_mut(|x| {{ *x = x.rotate_left(1); *x % 2 == 0 }}); *h = mix(*h, g_fold(&v, g_fold(&removed, 1))); }}"
            ),
            1 => format!(
                "{{ let mut v: Vec<{t}> = $0; let n = v.len(); let drained: Vec<{t}> = v.drain(($1 % (n + 1))..).collect(); let mut w = drained.clone(); w.extend(v.iter().rev()); w.truncate(($2 % 9) + 1); let (left, right) = w.split_at(w.len() / 2); *h = mix(*h, g_pair(&left.to_vec(), &right.to_vec())); let chunks: Vec<u64> = w.chunks_exact(2).map(|c| g_fold(c, 4)).collect(); *h = mix(*h, g_fold(&chunks, w.windows(3).count() as u64)); }}"
            ),
            _ => format!(
                "{{ let v: Vec<{t}> = $0; let mut grid = vec![vec![0 as {t}; 3]; ($1 % 4) + 1]; for (i, row) in grid.iter_mut().enumerate() {{ for (j, cell) in row.iter_mut().enumerate() {{ *cell = v.get(i * 3 + j).copied().unwrap_or(($2 % 7) as {t}); }} }} let flat: Vec<{t}> = grid.concat(); let transposed: Vec<{t}> = (0..3).flat_map(|j| grid.iter().map(move |row| row[j])).collect(); *h = mix(*h, g_pair(&flat, &transposed)); }}"
            ),
        };
        out.push(Stmt::line(template, vec![value, a, b]));
    }

    fn strings(&mut self, out: &mut Vec<Stmt>) {
        let text = self.expr(&Ty::String, 2);
        let number = self.expr(&Ty::Int(Int::I64), 2);
        let template = match self.prng.below(3) {
            0 => {
                "{ let s: String = $0; let words: Vec<&str> = s.split_whitespace().collect(); let indices: Vec<usize> = s.char_indices().map(|(i, _)| i).collect(); let upper: String = s.chars().flat_map(|c| c.to_uppercase()).collect(); *h = mix(*h, g_pair(&words.len(), &indices)); *h = mix(*h, upper.hsh() ^ s.bytes().rev().fold(0u64, |a, b| mix(a, b as u64))); let _ = $1; }"
            }
            1 => {
                "{ let n: i64 = $1; let text = format!(\"{:>12}|{:<+8}|{:^9x}|{:#010b}\", n, n % 1000, (n as u32) >> 3, (n as u8)); let parsed: Result<i64, _> = n.to_string().parse::<i64>(); let bad = \"12x\".parse::<i32>().is_err(); *h = mix(*h, text.hsh() ^ parsed.map_or(1, |v| v as u64) ^ bad as u64); println!(\"{}\", text); let _ = $0; }"
            }
            _ => {
                "{ let s: String = $0; let bytes = s.as_bytes().to_vec(); let lossy = String::from_utf8_lossy(&bytes[..bytes.len() / 2]).into_owned(); let mut parts: Vec<String> = s.split(|c: char| !c.is_alphanumeric()).filter(|p| !p.is_empty()).map(str::to_owned).collect(); parts.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b))); *h = mix(*h, lossy.hsh() ^ g_fold(&parts, s.len() as u64)); let _ = $1; }"
            }
        };
        out.push(Stmt::line(template, vec![text, number]));
    }

    fn raw_pointers(&mut self, out: &mut Vec<Stmt>) {
        let int = self.int();
        let t = int.name();
        let length = self.length(2, 12);
        let value = self.expr(&Ty::Int(int), 2);
        let index = self.expr(&Ty::usize(), 2);
        let template = format!(
            "{{ let mut arr = [0 as {t}; {length}]; let v: {t} = $0; let k = $1 % {length}; unsafe {{ let p = arr.as_mut_ptr(); for i in 0..{length} {{ p.add(i).write(v.wrapping_add(i as {t})); }} std::ptr::swap(p, p.add(k)); let q = p.add(k) as *const {t}; let read = q.read(); std::ptr::copy(p, p.add(1), {length} - 1); *p = read; }} let bytes = unsafe {{ std::slice::from_raw_parts(arr.as_ptr() as *const u8, std::mem::size_of_val(&arr)) }}; *h = mix(*h, g_fold(&arr, g_fold(bytes, std::mem::align_of::<{t}>() as u64))); }}"
        );
        out.push(Stmt::line(template, vec![value, index]));
    }

    fn unions(&mut self, out: &mut Vec<Stmt>) {
        let value = self.expr(&Ty::u64(), 2);
        let small = self.expr(&Ty::Int(Int::U16), 2);
        let template = "{ #[derive(Clone, Copy)] union Bits { word: u64, bytes: [u8; 8], halves: [u32; 2] } let mut b = Bits { word: $0 }; let s: u16 = $1; unsafe { b.bytes[1] ^= 0xa5; b.halves[1] = b.halves[1].rotate_left((s % 31) as u32); } let w = unsafe { b.word }; let m = std::mem::MaybeUninit::<[u16; 4]>::new([s, 2, 3, 4]); let arr = unsafe { m.assume_init() }; let t: [u8; 8] = unsafe { std::mem::transmute::<u64, [u8; 8]>(w) }; *h = mix(*h, g_fold(&t, g_fold(&arr, w))); }";
        out.push(Stmt::line(template, vec![value, small]));
    }

    fn peeking(&mut self, out: &mut Vec<Stmt>) {
        let (int, value) = self.int_vec();
        let t = int.name();
        let template = format!(
            "{{ let v: Vec<{t}> = $0; let mut it = v.iter().copied().peekable(); let mut runs: Vec<(u64, usize)> = Vec::new(); while let Some(x) = it.next() {{ let mut n = 1; while it.next_if(|y| *y == x).is_some() {{ n += 1; }} runs.push((x.hsh(), n)); }} let pairs: u64 = v.iter().zip(v.iter().skip(1)).filter(|(a, b)| a < b).count() as u64; let maxi = v.iter().enumerate().max_by_key(|(_, x)| **x).map_or(0, |(i, _)| i); *h = mix(*h, g_fold(&runs, pairs ^ maxi as u64)); let rpos = v.iter().rposition(|x| x.hsh() % 3 == 0).unwrap_or(99); *h = mix(*h, rpos as u64); }}"
        );
        out.push(Stmt::line(template, vec![value]));
    }

    fn seen_sets(&mut self, out: &mut Vec<Stmt>) {
        let seed = self.expr(&Ty::u64(), 2);
        let threads = self.between(1, 4);
        let keys = self.between(1, 3000);
        let width = *self.prng.pick(&[4usize, 8, 16, 24, 32]);
        out.push(Stmt::line(
            format!("{{ let seed: u64 = $0; let counts: Vec<(usize, u64)> = std::thread::scope(|s| {{ let handles: Vec<_> = (0..{threads}u64).map(|t| s.spawn(move || {{ let mut seen: std::collections::HashSet<[u8; {width}]> = std::collections::HashSet::new(); let mut hits = 0u64; for i in 0..{keys}u64 {{ let mut key = [0u8; {width}]; let word = seed.wrapping_add(i.wrapping_mul(t + 1)).wrapping_mul(0x9e37_79b9_7f4a_7c15); for (index, byte) in key.iter_mut().enumerate() {{ *byte = (word >> ((index % 8) * 8)) as u8 ^ (i % 97) as u8; }} if seen.contains(&key) {{ hits += 1; }} seen.insert(key); if i % 7 == 0 {{ seen.remove(&key); }} if i % 5 == 0 {{ seen.shrink_to_fit(); }} }} (seen.len(), hits) }})).collect(); handles.into_iter().map(|handle| handle.join().unwrap()).collect() }}); *h = mix(*h, counts.iter().fold(0u64, |a, (n, hits)| mix(a, (*n as u64) ^ hits.rotate_left(17)))); }}"),
            vec![seed],
        ));
    }

    fn sort_search(&mut self, out: &mut Vec<Stmt>) {
        let (int, value) = self.int_vec();
        let t = int.name();
        let probe = self.expr(&Ty::Int(int), 2);
        let template = format!(
            "{{ let mut v: Vec<{t}> = $0; let probe: {t} = $1; v.sort_by_key(|x| std::cmp::Reverse(*x)); v.reverse(); let found = v.binary_search(&probe); let part = v.partition_point(|x| *x < probe); let (evens, odds): (Vec<{t}>, Vec<{t}>) = v.iter().partition(|x| x.hsh() % 2 == 0); let mut s = v.clone(); s.sort_unstable_by(|a, b| b.cmp(a)); if !s.is_empty() {{ let middle = s.len() / 2; s.select_nth_unstable(middle); }} *h = mix(*h, found.map_or_else(|e| e as u64 + 1000, |i| i as u64) ^ part as u64 ^ g_pair(&evens, &odds) ^ s.get(s.len() / 2).map_or(0, |x| x.hsh())); }}"
        );
        out.push(Stmt::line(template, vec![value, probe]));
    }
    fn concurrency(&mut self, out: &mut Vec<Stmt>) {
        let seed = self.expr(&Ty::u64(), 2);
        let threads = self.between(1, 4);
        let n = self.between(1, 48);
        let template = match self.prng.below(6) {
            0 => format!(
                r#"{{ let seed: u64 = $0; let (tx, rx) = std::sync::mpsc::channel::<(u64, u64)>(); std::thread::scope(|s| {{ for t in 0..{threads}u64 {{ let tx = tx.clone(); s.spawn(move || {{ for i in 0..{n}u64 {{ tx.send((t, seed.wrapping_mul(i + 1).rotate_left(t as u32))).unwrap(); }} }}); }} }}); drop(tx); let mut got: Vec<(u64, u64)> = rx.iter().collect(); got.sort(); *h = mix(*h, got.iter().fold(got.len() as u64, |a, (t, v)| mix(a, t ^ v))); }}"#
            ),
            1 => format!(
                r#"{{ let seed: u64 = $0; let shared = std::sync::Arc::new(std::sync::Mutex::new(Vec::<u64>::new())); let table = std::sync::Arc::new(std::sync::RwLock::new(std::collections::BTreeMap::<u64, u64>::new())); let handles: Vec<std::thread::JoinHandle<u64>> = (0..{threads}u64).map(|t| {{ let shared = std::sync::Arc::clone(&shared); let table = table.clone(); std::thread::spawn(move || {{ let mut local = 0u64; for i in 0..{n}u64 {{ let v = seed ^ (t << 32) ^ i; shared.lock().unwrap().push(v.wrapping_mul(3)); table.write().unwrap().entry(v % 7).and_modify(|e| *e = e.wrapping_add(v)).or_insert(v); local = local.wrapping_add(v); }} local }}) }}).collect(); let locals: u64 = handles.into_iter().map(|j| j.join().unwrap()).fold(0, u64::wrapping_add); let mut v = std::sync::Arc::try_unwrap(shared).unwrap().into_inner().unwrap(); v.sort_unstable(); let t = table.read().unwrap().iter().fold(0u64, |a, (k, v)| mix(a, k ^ v)); *h = mix(*h, g_fold(&v, locals ^ t ^ std::sync::Arc::strong_count(&table) as u64)); }}"#
            ),
            2 => format!(
                r#"{{ use std::sync::atomic::{{AtomicBool, AtomicU64, AtomicUsize, Ordering}}; static TOTAL: AtomicU64 = AtomicU64::new(0); static PEAK: AtomicU64 = AtomicU64::new(0); let seed: u64 = $0; let before = TOTAL.load(Ordering::SeqCst); let flag = AtomicBool::new(false); let sum = AtomicU64::new(0); let slots: Vec<AtomicUsize> = (0..8).map(|_| AtomicUsize::new(0)).collect(); std::thread::scope(|s| {{ for t in 0..{threads}u64 {{ let (flag, slots, sum) = (&flag, &slots, &sum); s.spawn(move || {{ for i in 0..{n}u64 {{ let v = seed.wrapping_add(i * 31 + t); TOTAL.fetch_add(v & 0xffff, Ordering::Relaxed); PEAK.fetch_max(v & 0xfff, Ordering::AcqRel); slots[(v % 8) as usize].fetch_add(1, Ordering::Relaxed); let mut cur = sum.load(Ordering::Relaxed); loop {{ match sum.compare_exchange_weak(cur, cur.wrapping_add(v), Ordering::AcqRel, Ordering::Relaxed) {{ Ok(_) => break, Err(seen) => cur = seen, }} }} }} flag.fetch_or(t == 0, Ordering::SeqCst); }}); }} }}); let delta = TOTAL.load(Ordering::SeqCst).wrapping_sub(before); let counts: Vec<usize> = slots.iter().map(|a| a.load(Ordering::Relaxed)).collect(); *h = mix(*h, g_fold(&counts, delta ^ sum.into_inner() ^ PEAK.load(Ordering::SeqCst) ^ flag.load(Ordering::SeqCst) as u64)); }}"#
            ),
            3 => format!(
                r#"{{ let seed: u64 = $0; let pair = std::sync::Arc::new((std::sync::Mutex::new((0u64, 0u64)), std::sync::Condvar::new())); let barrier = std::sync::Arc::new(std::sync::Barrier::new({threads} + 1)); let workers: Vec<std::thread::JoinHandle<()>> = (0..{threads}u64).map(|t| {{ let pair = pair.clone(); let barrier = barrier.clone(); std::thread::spawn(move || {{ barrier.wait(); let (lock, cv) = &*pair; let mut g = lock.lock().unwrap(); while g.0 % {threads}u64 != t {{ g = cv.wait(g).unwrap(); }} g.0 += 1; g.1 = mix(g.1, seed ^ t); cv.notify_all(); }}) }}).collect(); barrier.wait(); for w in workers {{ w.join().unwrap(); }} let (lock, _) = &*pair; let g = lock.lock().unwrap(); *h = mix(*h, g.0 ^ g.1); }}"#
            ),
            4 => format!(
                r#"{{ thread_local! {{ static TL: std::cell::Cell<u64> = const {{ std::cell::Cell::new(1) }}; static BUF: std::cell::RefCell<Vec<u64>> = std::cell::RefCell::new(Vec::new()); }} static ONCE: std::sync::OnceLock<u64> = std::sync::OnceLock::new(); static LAZY: std::sync::LazyLock<Vec<u64>> = std::sync::LazyLock::new(|| (0..17u64).map(|i| i * i ^ 0x55).collect()); let seed: u64 = $0; let first = *ONCE.get_or_init(|| seed | 1); let got: Vec<u64> = std::thread::scope(|s| (0..{threads}u64).map(|t| s.spawn(move || {{ TL.with(|c| c.set(c.get().wrapping_mul(t + 3))); BUF.with_borrow_mut(|b| b.extend([t, seed])); TL.with(|c| c.get()) ^ BUF.with_borrow(|b| b.len() as u64) }})).collect::<Vec<_>>().into_iter().map(|j| j.join().unwrap()).collect()); TL.with(|c| c.set(c.get() + 1)); *h = mix(*h, g_fold(&got, first ^ LAZY[(seed % 17) as usize] ^ TL.with(|c| c.get()))); }}"#
            ),
            _ => format!(
                r#"{{ let seed: u64 = $0; let (to_worker, worker_rx) = std::sync::mpsc::sync_channel::<u64>(0); let (to_main, main_rx) = std::sync::mpsc::sync_channel::<u64>(1); let worker = std::thread::spawn(move || {{ let mut acc = 0u64; while let Ok(v) = worker_rx.recv() {{ acc = mix(acc, v); if to_main.send(acc).is_err() {{ break; }} }} acc }}); let mut trail = Vec::new(); for i in 0..{n}u64 {{ to_worker.send(seed.wrapping_add(i)).unwrap(); trail.push(main_rx.recv().unwrap()); }} drop(to_worker); let last = worker.join().unwrap(); *h = mix(*h, g_fold(&trail, last)); }}"#
            ),
        };
        out.push(Stmt::line(template, vec![seed]));
    }
}
