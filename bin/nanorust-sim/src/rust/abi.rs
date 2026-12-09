use super::ast::{Expr, Int, Stmt, Ty};
use super::expr::Gen;

impl Gen {
    pub fn abi_stmt(&mut self, out: &mut Vec<Stmt>) {
        match self.prng.weighted(&[4, 3, 2, 3, 3, 2, 3]) {
            0 => self.slice_match(out),
            1 => self.dyn_fns(out),
            2 => self.fn_mut(out),
            3 => self.shared_cell(out),
            4 => self.threads(out),
            5 => self.scoped_threads(out),
            _ => self.catch_unwind(out),
        }
    }

    fn slice_match(&mut self, out: &mut Vec<Stmt>) {
        let element = self.ty(1);
        let collection = if self.chance(500) {
            Ty::Vec(Box::new(element))
        } else {
            let length = self.length(0, 8);
            Ty::Array(Box::new(element), length)
        };
        let source = match self.place(&collection, false) {
            Some(place) => place,
            None => {
                let d = 2;
                let value = self.expr(&collection, d);
                Expr::op(
                    collection.clone(),
                    format!("{{ let s: {} = $0; s }}", collection.name()),
                    vec![value],
                )
            }
        };
        let template = match self.prng.below(3) {
            0 => {
                "match &$0[..] { [] => *h = mix(*h, 1), [a] => *h = mix(*h, a.hsh()), [a, b] => *h = mix(*h, g_pair(a, b)), [a, rest @ .., z] => *h = mix(*h, g_fold(rest, g_pair(a, z))) }"
            }
            1 => {
                "if let [first, second, ..] = &$0[..] { *h = mix(*h, g_pair(first, second)); } else if let [.., last] = &$0[..] { *h = mix(*h, last.hsh() ^ 9); }"
            }
            _ => {
                "match &$0[..] { [head @ .., tail] if head.len() % 2 == 0 => *h = mix(*h, g_fold(head, tail.hsh())), [_, middle @ .., _] => *h = mix(*h, middle.len() as u64), _ => *h = mix(*h, 3) }"
            }
        };
        out.push(Stmt::line(template, vec![source]));
    }

    fn u64_closure(&mut self) -> (String, Expr) {
        let name = self.fresh("a");
        let body = self.closure_body(&name, &Ty::u64(), &Ty::u64(), 3);
        (name, body)
    }

    fn dyn_fns(&mut self, out: &mut Vec<Stmt>) {
        let count = self.between(1, 3);
        let mut parts = Vec::new();
        let mut arguments = Vec::new();
        for slot in 0..count {
            let (name, body) = self.u64_closure();
            parts.push(format!("Box::new(move |{name}: u64| -> u64 {{ ${slot} }})"));
            arguments.push(body);
        }
        let slot = arguments.len();
        arguments.push(self.expr(&Ty::u64(), 2));
        let call = if self.chance(500) { "f(x)" } else { "(*f)(x).rotate_left(3)" };
        out.push(Stmt::line(
            format!(
                "{{ let fs: Vec<Box<dyn Fn(u64) -> u64>> = vec![{}]; let mut x: u64 = ${slot}; for f in fs.iter() {{ x = {call}; *h = mix(*h, x); }} }}",
                parts.join(", ")
            ),
            arguments,
        ));
    }

    fn fn_mut(&mut self, out: &mut Vec<Stmt>) {
        let a = self.expr(&Ty::u64(), 2);
        let b = self.expr(&Ty::u64(), 2);
        let template = match self.prng.below(2) {
            0 => {
                "{ let mut count = 0u64; let mut bump = |x: u64| { count = count.wrapping_add(x).rotate_left(5); count }; *h = mix(*h, bump($0)); *h = mix(*h, bump($1)); *h = mix(*h, count); }"
            }
            _ => {
                "{ let mut log: Vec<u64> = Vec::new(); let mut record = |x: u64| log.push(x ^ 0x55); record($0); record($1); let boxed: Box<dyn FnMut(u64) + '_> = Box::new(record); let mut boxed = boxed; boxed(7); drop(boxed); *h = mix(*h, g_fold(&log, 2)); }"
            }
        };
        out.push(Stmt::line(template, vec![a, b]));
    }

    fn shared_cell(&mut self, out: &mut Vec<Stmt>) {
        let ty = self.ty(2);
        let first = self.expr(&ty, 2);
        let second = self.expr(&ty, 2);
        let template = match self.prng.below(3) {
            0 => format!(
                "{{ let rc: Rc<RefCell<{t}>> = Rc::new(RefCell::new($0)); let other = Rc::clone(&rc); *other.borrow_mut() = $1; let snapshot = rc.borrow().clone(); *h = mix(*h, snapshot.hsh() ^ (Rc::strong_count(&rc) as u64)); drop(other); *h = mix(*h, Rc::strong_count(&rc) as u64); }}",
                t = ty.name()
            ),
            1 => format!(
                "{{ let cells: Vec<Rc<RefCell<{t}>>> = vec![Rc::new(RefCell::new($0)), Rc::new(RefCell::new($1))]; let weak = Rc::downgrade(&cells[0]); cells[1].swap(&cells[0]); *h = mix(*h, g_pair(&*cells[0].borrow(), &*cells[1].borrow())); *h = mix(*h, weak.upgrade().is_some() as u64 + Rc::weak_count(&cells[0]) as u64); }}",
                t = ty.name()
            ),
            _ => format!(
                "{{ let shared = Rc::new(RefCell::new(vec![$0])); let pushers: Vec<Rc<RefCell<Vec<{t}>>>> = (0..3).map(|_| Rc::clone(&shared)).collect(); for pusher in pushers.iter() {{ let value = $1; pusher.borrow_mut().push(value); }} *h = mix(*h, shared.borrow().hsh() ^ Rc::strong_count(&shared) as u64); }}",
                t = ty.name()
            ),
        };
        out.push(Stmt::line(template, vec![first, second]));
    }

    fn threads(&mut self, out: &mut Vec<Stmt>) {
        let start = self.expr(&Ty::u64(), 2);
        let threads = self.between(1, 4);
        let iterations = self.between(1, 200);
        let op = self.prng.pick(&[
            "fetch_add",
            "fetch_xor",
            "fetch_max",
            "fetch_min",
            "fetch_sub",
            "fetch_or",
            "fetch_and",
        ]);
        let template = if self.chance(500) {
            format!(
                "{{ let total = Arc::new(AtomicU64::new($0)); let handles: Vec<_> = (0..{threads}u64).map(|t| {{ let total = Arc::clone(&total); std::thread::spawn(move || {{ for k in 0..{iterations}u64 {{ total.{op}(k.wrapping_mul(t + 3) ^ 0x9e37, Ordering::Relaxed); }} }}) }}).collect(); for handle in handles {{ handle.join().unwrap(); }} *h = mix(*h, total.load(Ordering::SeqCst)); }}"
            )
        } else {
            format!(
                "{{ let seen = Arc::new(Mutex::new(Vec::<u64>::new())); let seed: u64 = $0; let handles: Vec<_> = (0..{threads}u64).map(|t| {{ let seen = Arc::clone(&seen); std::thread::spawn(move || {{ for k in 0..{iterations}u64 {{ seen.lock().unwrap().push(seed.wrapping_add(k * 31 + t)); }} t * 7 }}) }}).collect(); let joined: u64 = handles.into_iter().map(|handle| handle.join().unwrap()).fold(0, |a, b| a.wrapping_add(b)); let mut all = seen.lock().unwrap().clone(); all.sort_unstable(); *h = mix(*h, g_fold(&all, joined)); }}"
            )
        };
        out.push(Stmt::line(template, vec![start]));
    }

    fn scoped_threads(&mut self, out: &mut Vec<Stmt>) {
        let int = self.int();
        let ty = Ty::Int(int);
        let data = Expr::op(
            Ty::Vec(Box::new(ty.clone())),
            format!("($0..$0 + 48).collect::<Vec<{}>>()", int.name()),
            vec![self.small_literal(int, 20)],
        );
        let chunk = self.between(1, 17);
        out.push(Stmt::line(
            format!(
                "{{ let data: Vec<{t}> = $0; let sums: Vec<u64> = std::thread::scope(|s| {{ let handles: Vec<_> = data.chunks({chunk}).map(|chunk| s.spawn(move || chunk.iter().fold(0u64, |a, x| mix(a, x.hsh())))).collect(); handles.into_iter().map(|handle| handle.join().unwrap()).collect() }}); *h = mix(*h, g_fold(&sums, sums.len() as u64)); }}",
                t = int.name()
            ),
            vec![data],
        ));
    }

    fn catch_unwind(&mut self, out: &mut Vec<Stmt>) {
        let value = self.expr(&Ty::u64(), 2);
        let modulus = self.between(2, 5);
        let template = match self.prng.below(2) {
            0 => format!(
                "{{ let x: u64 = $0; let r = std::panic::catch_unwind(move || {{ if x % {modulus} == 0 {{ panic!(\"caught {{}}\", x); }} x.wrapping_mul(7) }}); *h = mix(*h, match r {{ Ok(v) => v, Err(e) => e.downcast_ref::<String>().map(|s| s.len() as u64).unwrap_or(1) }}); }}"
            ),
            _ => format!(
                "{{ struct DropMark<'a>(&'a std::cell::Cell<u64>); impl Drop for DropMark<'_> {{ fn drop(&mut self) {{ self.0.set(self.0.get().wrapping_mul(31).wrapping_add(17)); }} }} let x: u64 = $0; let dropped = std::cell::Cell::new(x ^ 0x5a5a); let v = vec![x, x ^ 1, x.rotate_left(9)]; let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {{ let _guard = DropMark(&dropped); let ok = v[(x % 3) as usize]; let index = (x % {modulus}) as usize + 3; v[index].wrapping_add(ok) }})); *h = mix(*h, r.unwrap_or(3) ^ dropped.get()); }}"
            ),
        };
        out.push(Stmt::line(template, vec![value]));
    }

    pub fn by_value_expr(&mut self, ty: &Ty, depth: u32) -> Option<Expr> {
        let a = self.expr(ty, depth - 1);
        if self.chance(500) {
            return Some(Expr::op(ty.clone(), "g_id($0)", vec![a]));
        }
        let b = self.expr(ty, depth - 1);
        let first = self.expr(&Ty::Bool, depth - 1);
        Some(Expr::op(ty.clone(), "g_pick2($0, $1, $2)", vec![a, b, first]))
    }

    pub fn nonzero_expr(&mut self, int: Int, depth: u32) -> Expr {
        let ty = Ty::NonZero(int);
        let raw = self.expr(&Ty::Int(int), depth.saturating_sub(1));
        let name = int.name();
        if self.chance(500) {
            Expr::op(
                ty,
                format!("NonZero::<{name}>::new($0).unwrap_or(NonZero::<{name}>::MAX)"),
                vec![raw],
            )
        } else {
            Expr::op(ty, format!("NonZero::<{name}>::new($0 | 1).unwrap()"), vec![raw])
        }
    }
}
