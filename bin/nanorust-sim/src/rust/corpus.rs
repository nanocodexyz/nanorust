use super::ast::{Expr, Int, Stmt, Ty};
use super::expr::Gen;

pub const CORPUS_ITEMS: &str = r#"pub mod corpus {
    use super::{mix, Hsh, DROPS};
    use std::future::Future;
    use std::pin::Pin;
    use std::sync::atomic::Ordering;
    use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};

    fn raw_clone(_: *const ()) -> RawWaker {
        RawWaker::new(std::ptr::null(), &VTABLE)
    }
    fn raw_noop(_: *const ()) {}
    static VTABLE: RawWakerVTable = RawWakerVTable::new(raw_clone, raw_noop, raw_noop, raw_noop);

    pub fn noop_waker() -> Waker {
        unsafe { Waker::from_raw(RawWaker::new(std::ptr::null(), &VTABLE)) }
    }

    pub fn block_on<F: Future>(future: F) -> F::Output {
        let waker = noop_waker();
        let mut cx = Context::from_waker(&waker);
        let mut future = std::pin::pin!(future);
        let mut polls = 0u32;
        loop {
            polls += 1;
            assert!(polls < 100_000, "future never finished");
            if let Poll::Ready(value) = future.as_mut().poll(&mut cx) {
                return value;
            }
        }
    }

    pub fn join_all<T>(mut futures: Vec<Pin<Box<dyn Future<Output = T>>>>) -> Vec<T> {
        let waker = noop_waker();
        let mut cx = Context::from_waker(&waker);
        let mut results: Vec<Option<T>> = futures.iter().map(|_| None).collect();
        let mut pending = futures.len();
        while pending > 0 {
            for (index, future) in futures.iter_mut().enumerate() {
                if results[index].is_some() {
                    continue;
                }
                if let Poll::Ready(value) = future.as_mut().poll(&mut cx) {
                    results[index] = Some(value);
                    pending -= 1;
                }
            }
        }
        results.into_iter().map(|value| value.expect("finished")).collect()
    }

    pub struct YieldNow(pub u32);

    impl Future for YieldNow {
        type Output = u32;
        fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<u32> {
            if self.0 == 0 {
                Poll::Ready(7)
            } else {
                self.0 -= 1;
                cx.waker().wake_by_ref();
                Poll::Pending
            }
        }
    }

    pub async fn step(x: u64, yields: u32) -> u64 {
        let k = YieldNow(yields).await;
        x.wrapping_mul(u64::from(k) + 3).rotate_left(5)
    }

    pub async fn chain(x: u64, depth: u32) -> u64 {
        let mut acc = x;
        for level in 0..depth {
            acc = step(acc ^ u64::from(level), level % 3).await;
        }
        acc
    }

    pub trait Visitor {
        fn visit(&mut self, x: u64);
        fn total(&self) -> u64;
        fn visit_all<I: IntoIterator<Item = u64>>(&mut self, items: I)
        where
            Self: Sized,
        {
            for x in items {
                self.visit(x);
            }
        }
        fn visit_with<F: Fn(u64) -> u64>(&mut self, x: u64, f: F)
        where
            Self: Sized,
        {
            self.visit(f(x));
        }
    }

    pub trait Named: Visitor {
        fn tag(&self) -> u8;
    }

    #[derive(Clone, Debug, Default)]
    pub struct SumVisitor(pub u64);

    #[derive(Clone, Debug, Default)]
    pub struct XorVisitor(pub u64, pub u32);

    impl Visitor for SumVisitor {
        fn visit(&mut self, x: u64) {
            self.0 = self.0.wrapping_add(x);
        }
        fn total(&self) -> u64 {
            self.0
        }
    }

    impl Visitor for XorVisitor {
        fn visit(&mut self, x: u64) {
            self.0 = (self.0 ^ x).rotate_left(self.1 % 64);
        }
        fn total(&self) -> u64 {
            self.0 ^ u64::from(self.1)
        }
    }

    impl Named for XorVisitor {
        fn tag(&self) -> u8 {
            (self.1 % 251) as u8
        }
    }

    impl dyn Visitor + '_ {
        pub fn visit_twice(&mut self, x: u64) {
            self.visit(x);
            self.visit(x.rotate_left(1));
        }
    }

    pub fn drive(visitor: &mut dyn Visitor, n: u64) -> u64 {
        for i in 0..n {
            visitor.visit(i.wrapping_mul(3));
        }
        visitor.visit_twice(n);
        visitor.total()
    }

    pub fn upcast(named: &mut dyn Named) -> u64 {
        let tag = named.tag();
        let visitor: &mut dyn Visitor = named;
        visitor.visit(u64::from(tag));
        visitor.total()
    }

    #[derive(Clone, Copy, Debug, PartialEq)]
    pub struct Ring<const N: usize> {
        pub items: [u64; N],
        pub head: usize,
    }

    impl<const N: usize> Ring<N> {
        pub fn new(seed: u64) -> Self {
            Ring { items: std::array::from_fn(|i| seed.wrapping_add(i as u64)), head: 0 }
        }
        pub fn push(&mut self, x: u64) {
            self.items[self.head % N] = x;
            self.head += 1;
        }
        pub fn sum(&self) -> u64 {
            self.items.iter().fold(N as u64, |a, x| mix(a, *x))
        }
    }

    pub fn window_sums<const W: usize>(xs: &[u64]) -> Vec<u64> {
        xs.windows(W).map(|w| w.iter().fold(0u64, |a, b| a.wrapping_add(*b))).collect()
    }

    pub fn rotate_array<T: Copy, const N: usize>(mut xs: [T; N], by: usize) -> [T; N] {
        if N > 0 {
            xs.rotate_left(by % N);
        }
        xs
    }

    pub struct Collatz {
        pub n: u64,
        pub left: u32,
    }

    impl Iterator for Collatz {
        type Item = u64;
        fn next(&mut self) -> Option<u64> {
            if self.left == 0 || self.n <= 1 {
                return None;
            }
            self.left -= 1;
            self.n = if self.n % 2 == 0 { self.n / 2 } else { self.n.wrapping_mul(3).wrapping_add(1) };
            Some(self.n)
        }
    }

    pub fn evens<I: Iterator<Item = u64>>(it: I) -> impl Iterator<Item = u64> {
        it.filter(|x| x % 2 == 0)
    }

    pub fn pairwise<T: Copy, I: IntoIterator<Item = T>>(it: I) -> impl Iterator<Item = (T, T)>
    where
        I::IntoIter: Clone,
    {
        let iter = it.into_iter();
        iter.clone().zip(iter.skip(1))
    }

    pub const T_NESTED: &[u8] = &{
        const INNER: [u8; 4] = [1, 2, 3, 4];
        INNER
    };

    pub const T_PROMOTED: &[&[u8]] = &[
        &[5, 6, 7],
        &{
            const INNER_SLICE: [u8; 3] = [8, 9, 10];
            INNER_SLICE
        },
    ];

    pub fn checksum<I>(it: I) -> u64
    where
        I: IntoIterator,
        I::Item: Hsh,
    {
        let base = const { (T_NESTED[0] as u64) + (T_PROMOTED[1][2] as u64) + 0x6c };
        it.into_iter().fold(base, |a, x| mix(a, x.hsh()))
    }

    #[derive(Debug, Clone, PartialEq)]
    pub enum Problem {
        Parse(String),
        Range { value: i64, limit: i64 },
        Empty,
    }

    impl std::fmt::Display for Problem {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match self {
                Problem::Parse(text) => write!(f, "cannot parse {text:?}"),
                Problem::Range { value, limit } => write!(f, "{value} exceeds {limit}"),
                Problem::Empty => f.write_str("empty input"),
            }
        }
    }

    impl std::error::Error for Problem {}

    impl From<std::num::ParseIntError> for Problem {
        fn from(error: std::num::ParseIntError) -> Problem {
            Problem::Parse(error.to_string())
        }
    }

    pub fn parse_all(text: &str, limit: i64) -> Result<Vec<i64>, Problem> {
        if text.trim().is_empty() {
            return Err(Problem::Empty);
        }
        let mut out = Vec::new();
        for part in text.split(',') {
            let value: i64 = part.trim().parse()?;
            if value.abs() > limit {
                return Err(Problem::Range { value, limit });
            }
            out.push(value);
        }
        Ok(out)
    }

    pub fn total(text: &str, limit: i64) -> Result<i64, Box<dyn std::error::Error>> {
        let values = parse_all(text, limit)?;
        let first = values.first().copied().ok_or("no first value")?;
        Ok(values.iter().fold(first, |a, b| a.wrapping_mul(3).wrapping_add(*b)))
    }

    pub trait Store {
        type Key: Copy + Ord + Hsh;
        type Value: Clone + Hsh;
        fn put(&mut self, key: Self::Key, value: Self::Value) -> Option<Self::Value>;
        fn keys(&self) -> Vec<Self::Key>;
        fn digest(&self) -> u64 {
            self.keys().iter().fold(0x51, |a, k| mix(a, k.hsh()))
        }
    }

    #[derive(Default)]
    pub struct VecStore<V> {
        pub entries: Vec<(u32, V)>,
    }

    impl<V: Clone + Hsh> Store for VecStore<V> {
        type Key = u32;
        type Value = V;
        fn put(&mut self, key: u32, value: V) -> Option<V> {
            match self.entries.binary_search_by_key(&key, |(k, _)| *k) {
                Ok(index) => Some(std::mem::replace(&mut self.entries[index].1, value)),
                Err(index) => {
                    self.entries.insert(index, (key, value));
                    None
                }
            }
        }
        fn keys(&self) -> Vec<u32> {
            self.entries.iter().map(|(k, _)| *k).collect()
        }
    }

    pub fn fill<S: Store<Key = u32>>(store: &mut S, values: impl IntoIterator<Item = S::Value>) -> u64 {
        let mut replaced = 0u64;
        for (index, value) in values.into_iter().enumerate() {
            if let Some(old) = store.put((index % 5) as u32, value) {
                replaced = mix(replaced, old.hsh());
            }
        }
        replaced ^ store.digest()
    }

    pub struct Pairs<I: Iterator> {
        pub inner: I,
    }

    impl<I: Iterator> Iterator for Pairs<I> {
        type Item = (I::Item, I::Item);
        fn next(&mut self) -> Option<Self::Item> {
            let first = self.inner.next()?;
            let second = self.inner.next()?;
            Some((first, second))
        }
    }

    pub fn adder(k: u64) -> impl Fn(u64) -> u64 {
        move |x| x.wrapping_add(k)
    }

    pub fn compose<A, B, C>(f: impl Fn(A) -> B, g: impl Fn(B) -> C) -> impl Fn(A) -> C {
        move |x| g(f(x))
    }

    pub fn shout(text: &str) -> std::borrow::Cow<'_, str> {
        if text.chars().any(|c| c.is_lowercase()) { std::borrow::Cow::Owned(text.to_uppercase()) } else { std::borrow::Cow::Borrowed(text) }
    }

    pub struct Bomb(pub u64, pub u64);

    impl Drop for Bomb {
        fn drop(&mut self) {
            let _ = DROPS.fetch_update(Ordering::SeqCst, Ordering::SeqCst, |d| Some(mix(d, self.0)));
            if !std::thread::panicking() && self.0 % self.1.max(2) == 0 {
                panic!("bomb {}", self.0);
            }
        }
    }
    pub struct Guard<'a>(pub &'a std::cell::Cell<u64>, pub u64);

    impl Drop for Guard<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get().wrapping_mul(31).wrapping_add(self.1));
        }
    }

    #[inline(never)]
    pub fn dive(log: &std::cell::Cell<u64>, n: u32, depth: u32, at: u32) -> u64 {
        let _g = Guard(log, u64::from(n) + 1);
        if n == at {
            let v: Vec<u64> = Vec::new();
            return v[n as usize];
        }
        if n >= depth {
            return u64::from(n);
        }
        dive(log, n + 1, depth, at) + 1
    }

    #[inline]
    pub fn dive_a(log: &std::cell::Cell<u64>, n: u32, depth: u32, at: u32) -> u64 {
        let _g = Guard(log, 40 + u64::from(n));
        if n == at {
            panic!("dive_a {n}");
        }
        if n >= depth { u64::from(n) } else { dive_b(log, n + 1, depth, at).wrapping_mul(3) }
    }

    #[inline(never)]
    pub fn dive_b(log: &std::cell::Cell<u64>, n: u32, depth: u32, at: u32) -> u64 {
        let _g = Guard(log, 60 + u64::from(n));
        let _h = Guard(log, 80 + u64::from(n));
        if n == at {
            None::<u64>.expect("dive_b");
        }
        if n >= depth { u64::from(n) } else { dive_a(log, n + 1, depth, at) + 7 }
    }

    pub fn dive_loop(log: &std::cell::Cell<u64>, depth: u32, at: u32) -> u64 {
        let mut acc = 0u64;
        for i in 0..=depth {
            let _g = Guard(log, 100 + u64::from(i));
            if i == at {
                let slice: &[u64] = &[1, 2];
                acc += slice[i as usize + 2];
            }
            acc = acc.wrapping_add(dive(log, i, depth, depth + 9));
        }
        acc
    }

    pub fn dive_closure(log: &std::cell::Cell<u64>, depth: u32, at: u32) -> u64 {
        let step = |k: u32| -> u64 {
            let _g = Guard(log, 200 + u64::from(k));
            if k == at {
                panic!("closure {k}");
            }
            u64::from(k) * 5
        };
        let nested = |k: u32| -> u64 {
            let _g = Guard(log, 300 + u64::from(k));
            step(k) + dive_a(log, k, k + 1, at + 50)
        };
        (0..=depth).map(nested).sum()
    }

    pub fn partition_in_blocks<T, F>(v: &mut [T], pivot: &T, is_less: &F) -> usize
    where
        F: Fn(&T, &T) -> bool,
    {
        const BLOCK: usize = 128;

        let mut l = v.as_mut_ptr();
        let mut block_l = BLOCK;
        let mut start_l = std::ptr::null_mut();
        let mut end_l = std::ptr::null_mut();
        let mut offsets_l = [std::mem::MaybeUninit::<u8>::uninit(); BLOCK];

        let mut r = unsafe { l.add(v.len()) };
        let mut block_r = BLOCK;
        let mut start_r = std::ptr::null_mut();
        let mut end_r = std::ptr::null_mut();
        let mut offsets_r = [std::mem::MaybeUninit::<u8>::uninit(); BLOCK];

        fn width<T>(l: *mut T, r: *mut T) -> usize {
            assert!(std::mem::size_of::<T>() > 0);
            (r as usize - l as usize) / std::mem::size_of::<T>()
        }

        loop {
            let is_done = width(l, r) <= 2 * BLOCK;

            if is_done {
                let mut rem = width(l, r);
                if start_l < end_l || start_r < end_r {
                    rem -= BLOCK;
                }
                if start_l < end_l {
                    block_r = rem;
                } else if start_r < end_r {
                    block_l = rem;
                } else {
                    block_l = rem / 2;
                    block_r = rem - block_l;
                }
            }

            if start_l == end_l {
                start_l = offsets_l.as_mut_ptr() as *mut u8;
                end_l = start_l;
                let mut elem = l;

                for i in 0..block_l {
                    unsafe {
                        *end_l = i as u8;
                        end_l = end_l.offset(!is_less(&*elem, pivot) as isize);
                        elem = elem.offset(1);
                    }
                }
            }

            if start_r == end_r {
                start_r = offsets_r.as_mut_ptr() as *mut u8;
                end_r = start_r;
                let mut elem = r;

                for i in 0..block_r {
                    unsafe {
                        elem = elem.offset(-1);
                        *end_r = i as u8;
                        end_r = end_r.offset(is_less(&*elem, pivot) as isize);
                    }
                }
            }

            let count = std::cmp::min(width(start_l, end_l), width(start_r, end_r));

            if count > 0 {
                macro_rules! left {
                    () => {
                        l.offset(*start_l as isize)
                    };
                }
                macro_rules! right {
                    () => {
                        r.offset(-(*start_r as isize) - 1)
                    };
                }

                unsafe {
                    let tmp = std::ptr::read(left!());
                    std::ptr::copy_nonoverlapping(right!(), left!(), 1);

                    for _ in 1..count {
                        start_l = start_l.offset(1);
                        std::ptr::copy_nonoverlapping(left!(), right!(), 1);
                        start_r = start_r.offset(1);
                        std::ptr::copy_nonoverlapping(right!(), left!(), 1);
                    }

                    std::ptr::copy_nonoverlapping(&tmp, right!(), 1);
                    std::mem::forget(tmp);
                    start_l = start_l.offset(1);
                    start_r = start_r.offset(1);
                }
            }

            if start_l == end_l {
                l = unsafe { l.add(block_l) };
            }

            if start_r == end_r {
                r = unsafe { r.sub(block_r) };
            }

            if is_done {
                break;
            }
        }

        if start_l < end_l {
            while start_l < end_l {
                unsafe {
                    end_l = end_l.offset(-1);
                    std::ptr::swap(l.offset(*end_l as isize), r.offset(-1));
                    r = r.offset(-1);
                }
            }
            width(v.as_mut_ptr(), r)
        } else if start_r < end_r {
            while start_r < end_r {
                unsafe {
                    end_r = end_r.offset(-1);
                    std::ptr::swap(l, r.offset(-(*end_r as isize) - 1));
                    l = l.offset(1);
                }
            }
            width(v.as_mut_ptr(), l)
        } else {
            width(v.as_mut_ptr(), l)
        }
    }

    pub fn check_partition_blocks(seed: u64) -> u64 {
        let mut acc = seed;
        let mut s = seed ^ 0x9e37_79b9_7f4a_7c15;
        for &len in &[256usize, 257, 302, 500] {
            for &m in &[5i32, 10, 100] {
                let mut v: Vec<i32> = (0..len)
                    .map(|_| {
                        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                        ((s >> 33) as i32).rem_euclid(m)
                    })
                    .collect();
                let pv = v[len / 2];
                let want = v.iter().filter(|&&x| x < pv).count();
                let got = partition_in_blocks(&mut v, &pv, &|a, b| a < b);
                assert_eq!(got, want);
                assert!(v[..got].iter().all(|&x| x < pv));
                assert!(v[got..].iter().all(|&x| x >= pv));
                let sum_l: i64 = v[..got].iter().map(|&x| i64::from(x)).sum();
                let sum_r: i64 = v[got..].iter().map(|&x| i64::from(x)).sum();
                acc = mix(acc, (len as u64) ^ ((got as u64) << 16) ^ (sum_l as u64) ^ (sum_r as u64).rotate_left(13));
            }
        }
        acc
    }

}
"#;

impl Gen {
    pub fn corpus_stmt(&mut self, out: &mut Vec<Stmt>) {
        match self.prng.weighted(&[3, 2, 3, 3, 2, 3, 3, 3, 3, 5, 5]) {
            10 => self.partition_blocks(out),
            9 => self.unwind_dives(out),
            7 => self.errors(out),
            8 => self.associated(out),
            0 => self.async_block(out),
            1 => self.async_join(out),
            2 => self.visitors(out),
            3 => self.const_generics(out),
            4 => self.rotate(out),
            5 => self.iterator_generics(out),
            _ => self.drop_panics(out),
        }
    }

    fn u64_expr(&mut self) -> Expr {
        self.expr(&Ty::u64(), 2)
    }

    fn async_block(&mut self, out: &mut Vec<Stmt>) {
        let a = self.u64_expr();
        let b = self.u64_expr();
        let depth = self.between(0, 5);
        out.push(Stmt::line(
            format!("{{ let x: u64 = $0; let y: u64 = $1; *h = mix(*h, corpus::block_on(async move {{ let a = corpus::step(x, 2).await; let b = corpus::chain(a ^ y, {depth}).await; let c = async {{ a.wrapping_sub(b) }}.await; a.wrapping_add(b) ^ c }})); }}"),
            vec![a, b],
        ));
    }

    fn async_join(&mut self, out: &mut Vec<Stmt>) {
        let a = self.u64_expr();
        let count = self.between(1, 6);
        out.push(Stmt::line(
            format!("{{ let x: u64 = $0; let futures: Vec<std::pin::Pin<Box<dyn std::future::Future<Output = u64>>>> = (0..{count}u64).map(|i| Box::pin(corpus::chain(x.wrapping_add(i), (i % 4) as u32)) as std::pin::Pin<Box<dyn std::future::Future<Output = u64>>>).collect(); *h = mix(*h, g_fold(&corpus::join_all(futures), {count})); }}"),
            vec![a],
        ));
    }

    fn visitors(&mut self, out: &mut Vec<Stmt>) {
        let a = self.u64_expr();
        let b = self.u64_expr();
        let rounds = self.between(0, 9);
        let template = format!(
            "{{ let x: u64 = $0; let y: u64 = $1; let mut sum = corpus::SumVisitor(x); corpus::Visitor::visit_all(&mut sum, [y, 2, 3].into_iter().map(|v| v ^ 5)); corpus::Visitor::visit_with(&mut sum, y, |v| v.rotate_left(3)); let mut xor = corpus::XorVisitor(y, (x % 97) as u32); *h = mix(*h, corpus::upcast(&mut xor)); let mut visitors: Vec<Box<dyn corpus::Visitor>> = vec![Box::new(sum), Box::new(xor), Box::new(corpus::SumVisitor::default())]; for visitor in visitors.iter_mut() {{ *h = mix(*h, corpus::drive(visitor.as_mut(), {rounds})); }} }}"
        );
        out.push(Stmt::line(template, vec![a, b]));
    }

    fn const_generics(&mut self, out: &mut Vec<Stmt>) {
        let a = self.u64_expr();
        let size = self.between(1, 9);
        let window = self.between(1, 4);
        let pushes = self.between(0, 20);
        let vec = self.expr(&Ty::Vec(Box::new(Ty::u64())), 2);
        out.push(Stmt::line(
            format!("{{ let mut ring = corpus::Ring::<{size}>::new($0); for i in 0..{pushes}u64 {{ ring.push(i.wrapping_mul(ring.head as u64 + 1)); }} let xs: Vec<u64> = $1; *h = mix(*h, ring.sum() ^ g_fold(&corpus::window_sums::<{window}>(&xs), ring.head as u64)); }}"),
            vec![a, vec],
        ));
    }

    fn rotate(&mut self, out: &mut Vec<Stmt>) {
        let int = self.int();
        let length = self.length(0, 12);
        let array = Ty::Array(Box::new(Ty::Int(int)), length);
        let value = self.expr(&array, 2);
        let by = self.expr(&Ty::usize(), 2);
        out.push(Stmt::line(
            format!(
                "{{ let a: [{}; {length}] = $0; *h = mix(*h, corpus::rotate_array(a, $1).hsh()); }}",
                int.name()
            ),
            vec![value, by],
        ));
    }

    fn iterator_generics(&mut self, out: &mut Vec<Stmt>) {
        let a = self.u64_expr();
        let steps = self.between(0, 40);
        let vec = self.expr(&Ty::Vec(Box::new(Ty::Int(Int::U32))), 2);
        let template = match self.prng.below(3) {
            0 => format!(
                "{{ let start: u64 = $0; let xs: Vec<u32> = $1; let c = corpus::Collatz {{ n: start % 1000 + 2, left: {steps} }}; let total = corpus::checksum(corpus::evens(c).zip(corpus::pairwise(xs.iter().copied())).map(|(e, (p, q))| e ^ u64::from(p) ^ u64::from(q).rotate_left(7))); *h = mix(*h, total); }}"
            ),
            1 => format!(
                "{{ let start: u64 = $0; let xs: Vec<u32> = $1; let succ: Vec<u64> = std::iter::successors(Some(start | 1), |x| if *x > 1_000_000 {{ None }} else {{ Some(x.wrapping_mul(3)) }}).take({steps}).collect(); let mut n = 0u32; let counter: Vec<u32> = std::iter::from_fn(|| {{ n += 1; (n <= 5).then_some(n) }}).collect(); let scanned: Vec<u64> = xs.iter().scan(start, |acc, x| {{ *acc = acc.wrapping_add(u64::from(*x)); Some(*acc) }}).fuse().collect(); let cyc: u64 = counter.iter().cycle().take({steps} + 3).fold(0u64, |a, x| mix(a, u64::from(*x))); *h = mix(*h, corpus::checksum(succ) ^ corpus::checksum(scanned) ^ cyc); }}"
            ),
            _ => format!(
                "{{ let start: u64 = $0; let xs: Vec<u32> = $1; let grouped: std::collections::BTreeMap<u32, Vec<u32>> = xs.iter().fold(std::collections::BTreeMap::new(), |mut m, x| {{ m.entry(x % 4).or_insert_with(Vec::new).push(*x); m }}); let flat: Vec<u64> = grouped.iter().flat_map(|(k, vs)| vs.iter().map(move |v| u64::from(*v) * u64::from(*k + 1))).collect(); let best = flat.iter().copied().max_by(|a, b| (a % 7).cmp(&(b % 7)).then(b.cmp(a))); let chunks: u64 = flat.chunks({}).map(|c| corpus::checksum(c.iter().copied())).fold(start, |a, b| a ^ b); *h = mix(*h, chunks ^ best.unwrap_or(1)); }}",
                1 + steps % 5
            ),
        };
        out.push(Stmt::line(template, vec![a, vec]));
    }

    fn errors(&mut self, out: &mut Vec<Stmt>) {
        let values = self.expr(&Ty::Vec(Box::new(Ty::Int(Int::I16))), 2);
        let limit = self.between(0, 40_000);
        let junk = self.prng.pick(&["", "7", "3,x", "1, 2, 3", " ", "-5,40000", "12,-3,9"]).to_string();
        out.push(Stmt::line(
            format!("{{ let values: Vec<i16> = $0; let text = values.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(\",\"); for input in [text.as_str(), {junk:?}] {{ match corpus::parse_all(input, {limit}) {{ Ok(parsed) => *h = mix(*h, g_fold(&parsed, 1)), Err(problem @ corpus::Problem::Range {{ .. }}) => *h = mix(*h, problem.to_string().hsh()), Err(other) => *h = mix(*h, format!(\"{{other}} {{other:?}}\").hsh()) }} match corpus::total(input, {limit}) {{ Ok(value) => *h = mix(*h, value as u64), Err(error) => *h = mix(*h, error.to_string().len() as u64) }} }} let shouted = corpus::shout(&text); *h = mix(*h, shouted.hsh() ^ matches!(shouted, std::borrow::Cow::Borrowed(_)) as u64); }}"),
            vec![values],
        ));
    }

    fn associated(&mut self, out: &mut Vec<Stmt>) {
        let ty = self.ty(1);
        let values = self.expr(&Ty::Vec(Box::new(ty.clone())), 2);
        let k = self.u64_expr();
        out.push(Stmt::line(
            format!("{{ let values: Vec<{}> = $0; let mut store: corpus::VecStore<{}> = corpus::VecStore {{ entries: Vec::new() }}; *h = mix(*h, corpus::fill(&mut store, values.clone())); let pairs = corpus::Pairs {{ inner: values.iter() }}.map(|(a, b)| g_pair(a, b)).fold(0u64, mix); let f = corpus::compose(corpus::adder($1), |x: u64| x.rotate_left(7)); let g = corpus::compose(f, corpus::adder(3)); *h = mix(*h, pairs ^ g(store.entries.len() as u64)); }}", ty.name(), ty.name()),
            vec![values, k],
        ));
    }

    fn drop_panics(&mut self, out: &mut Vec<Stmt>) {
        let a = self.u64_expr();
        let modulus = self.between(2, 5);
        let template = match self.prng.below(3) {
            0 => format!(
                "{{ let x: u64 = $0; let r = std::panic::catch_unwind(move || {{ let _bomb = corpus::Bomb(x, {modulus}); x.wrapping_mul(3) }}); *h = mix(*h, r.unwrap_or(11)); }}"
            ),
            1 => format!(
                "{{ let x: u64 = $0; let r = std::panic::catch_unwind(move || {{ let _outer = corpus::Bomb(x.wrapping_add(1), {modulus}); let _inner = corpus::Bomb(x, {modulus}); if x % 2 == 0 {{ panic!(\"first {{}}\", x); }} x }}); *h = mix(*h, r.map_or(13, |v| v ^ 1)); }}"
            ),
            _ => format!(
                "{{ let x: u64 = $0; let r = std::panic::catch_unwind(move || {{ let bombs: Vec<corpus::Bomb> = (0..4u64).map(|i| corpus::Bomb(x.wrapping_add(i * {modulus}) | 1, 1 << 40)).collect(); drop(bombs); let _last = corpus::Bomb(x, {modulus}); x.rotate_left(9) }}); *h = mix(*h, r.unwrap_or(17)); }}"
            ),
        };
        out.push(Stmt::line(template, vec![a]));
    }
    fn unwind_dives(&mut self, out: &mut Vec<Stmt>) {
        let x = self.u64_expr();
        let call = *self.prng.pick(&[
            "corpus::dive(&log, 0, depth, at)",
            "corpus::dive_a(&log, 0, depth, at)",
            "corpus::dive_b(&log, 0, depth, at)",
            "corpus::dive_loop(&log, depth, at)",
            "corpus::dive_closure(&log, depth, at)",
            "(0..depth).map(|k| corpus::dive(&log, k, depth, at.wrapping_add(k))).fold(0u64, u64::wrapping_add)",
        ]);
        let template = r#"{ let x: u64 = $0; let log = std::cell::Cell::new(1u64); let depth = (x % 6) as u32 + 1; let at = ((x >> 8) % u64::from(depth + 2)) as u32; let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { let _outer = corpus::Guard(&log, 7); CALL_HERE })); println!("dive {} {} {}", log.get(), r.is_err(), r.as_ref().map_or(0, |v| *v)); *h = mix(*h, log.get() ^ r.map_or(999, |v| v)); }"#.replace("CALL_HERE", call);
        out.push(Stmt::line(template, vec![x]));
    }

    fn partition_blocks(&mut self, out: &mut Vec<Stmt>) {
        let x = self.u64_expr();
        out.push(Stmt::line(
            "{ let seed: u64 = $0; *h = mix(*h, corpus::check_partition_blocks(seed)); }".to_string(),
            vec![x],
        ));
    }
}
