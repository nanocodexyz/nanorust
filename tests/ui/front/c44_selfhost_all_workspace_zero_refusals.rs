// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/seed/src" "%t.dir/home" "%t.dir/ws/core_a/src" "%t.dir/ws/app_b/src" "%t.dir/t1" "%t.dir/t4"
// RUN: python3 -c "import os, pathlib, subprocess, sys; q = chr(34); nl = chr(10); src = pathlib.Path(sys.argv[1]).read_text(); parts = src.split(nl + '// === ' + 'SPLIT ===' + nl); lib_a = nl.join(l for l in parts[1].splitlines() if not l.startswith('//')); lib_b = nl.join(l for l in parts[2].splitlines() if not l.startswith('//')); root_d, nanorust = pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3]); bd = nanorust.parent; backend = bd / 'librustc_codegen_nanorust.so'; nf = bd / 'nanorust-front'; ws = root_d / 'ws'; (ws / 'Cargo.toml').write_text(f'[workspace]{nl}members = [{q}core_a{q}, {q}app_b{q}]{nl}resolver = {q}2{q}{nl}'); (ws / 'core_a/Cargo.toml').write_text(f'[package]{nl}name = {q}core_a{q}{nl}version = {q}0.1.0{q}{nl}edition = {q}2024{q}{nl}'); (ws / 'app_b/Cargo.toml').write_text(f'[package]{nl}name = {q}app_b{q}{nl}version = {q}0.1.0{q}{nl}edition = {q}2024{q}{nl}[dependencies]{nl}core_a = {{ path = {q}../core_a{q} }}{nl}'); (ws / 'core_a/src/lib.rs').write_text(lib_a); (ws / 'app_b/src/lib.rs').write_text(lib_b); td = bd.parent; repo = td.parent; (subprocess.run(['cargo', 'build', '--release', '--locked', '-p', 'nanorust-front-bin', '--manifest-path', str(repo / 'Cargo.toml'), '--target-dir', str(td)], check=True) if not nf.exists() else None); env_home = os.environ.get('NANORUST_HOME'); sysroot = None; (None if not env_home else (sysroot := next((p.parent for p in (pathlib.Path(env_home) / 'sysroot-export').rglob('*.nrx')), None) if (pathlib.Path(env_home) / 'sysroot-export').exists() else None)); (None if sysroot else ((root_d / 'seed/Cargo.toml').write_text(f'[package]{nl}name = {q}seed_c44{q}{nl}version = {q}0.1.0{q}{nl}edition = {q}2024{q}{nl}'), (root_d / 'seed/src/main.rs').write_text('fn main() {}' + nl), subprocess.run([str(nanorust), 'build', '--manifest-path', str(root_d / 'seed/Cargo.toml')], env={**os.environ, 'NANORUST_HOME': str(root_d / 'home'), 'NANORUST_BACKEND': str(backend), 'NANORUST_BACKEND_BY_PATH': '1', 'NANORUST_COLD_FRONT': '0', 'CARGO_TARGET_DIR': str(root_d / 'seed/target'), 'NANORUST_STORE': str(root_d / 'seed/store'), 'CARGO_BUILD_JOBS': '2'}, check=True), (sysroot := next(p.parent for p in (root_d / 'home').rglob('*.nrx'))))); r1 = subprocess.run([str(nf), 'compile-graph', str(ws), '--emit-dir', str(root_d / 't1'), '--jobs', '1', '--strict', '--verbose', '--deps', str(sysroot)], capture_output=True, text=True); assert r1.returncode == 0, r1.stdout + r1.stderr; r4 = subprocess.run([str(nf), 'compile-graph', str(ws), '--emit-dir', str(root_d / 't4'), '--jobs', '4', '--strict', '--verbose', '--deps', str(sysroot)], capture_output=True, text=True); assert r4.returncode == 0, r4.stdout + r4.stderr; out1 = r1.stdout + r1.stderr; out4 = r4.stdout + r4.stderr; assert 'failed=0' in out1 and 'sig_err=0 refused=0' in out1, out1; assert 'failed=0' in out4 and 'sig_err=0 refused=0' in out4, out4; f1 = sorted((root_d / 't1').iterdir()); f4 = sorted((root_d / 't4').iterdir()); assert [p.name for p in f1] == [p.name for p in f4] and len(f1) == 4, (f1, f4); assert all(a.read_bytes() == b.read_bytes() for a, b in zip(f1, f4)), 'T1 != T4 mismatch'; print('c44-selfhost-all-workspace-zero-refusals-ok')" "%s" "%t.dir" "%nanorust" | %FileCheck "%s"

// CHECK: c44-selfhost-all-workspace-zero-refusals-ok

// === SPLIT ===
pub const SLOT_COUNT: usize = 8;
pub const TAG_ALPHA: u8 = 1;
pub const TAG_BETA: u8 = 2;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BitMask(pub u64);

impl BitMask {
    pub const EMPTY: BitMask = BitMask(0);

    pub fn iter(self) -> impl Iterator<Item = u32> {
        let mut bits = self.0;
        core::iter::from_fn(move || {
            if bits == 0 {
                return None;
            }
            let idx = bits.trailing_zeros();
            bits &= bits - 1;
            Some(idx)
        })
    }
}

pub struct Env<'a> {
    pub reader: Option<&'a dyn Fn(u32) -> u32>,
}

pub trait Sink {
    fn push(&mut self, v: u32);
    fn push_default(&mut self) {
        self.push(99);
    }
}

pub struct VecSink {
    pub out: Vec<u32>,
}

impl Sink for VecSink {
    fn push(&mut self, v: u32) {
        self.out.push(v);
    }
}

pub fn drive(sink: &mut dyn Sink, f: &mut dyn FnMut(u32) -> u32) {
    sink.push(f(7));
    sink.push_default();
}

pub fn for_each_val<F: FnMut(u32)>(vals: &[u32], mut f: F) {
    for &v in vals {
        f(v);
    }
}

pub struct InlineBuf<T: Copy, const N: usize> {
    data: [T; N],
    len: usize,
}

impl<T: Copy, const N: usize> InlineBuf<T, N> {
    pub fn new(fill: T) -> Self {
        Self { data: [fill; N], len: 0 }
    }

    pub fn push(&mut self, item: T) {
        if self.len < N {
            self.data[self.len] = item;
            self.len += 1;
        }
    }
}

impl<'a, T: Copy, const N: usize> IntoIterator for &'a InlineBuf<T, N> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.data[..self.len].iter()
    }
}
// === SPLIT ===
use core_a::{BitMask, Env, InlineBuf, SLOT_COUNT, TAG_ALPHA, TAG_BETA, VecSink, drive, for_each_val};

pub struct FixedTable {
    pub slots: [u32; SLOT_COUNT],
}

pub fn read_env(env: &Env<'_>, x: u32) -> u32 {
    match env.reader {
        Some(f) => f(x),
        None => x,
    }
}

pub fn classify(tag: u8, opt: Option<u32>) -> u32 {
    match tag {
        TAG_ALPHA if let Some(v) = opt && v > 0 => v + 1,
        TAG_BETA => 20,
        _ => 0,
    }
}

pub fn run_all(items: &[(String, String)], mask: BitMask) -> u32 {
    let mut total = 0u32;
    let mut buf: InlineBuf<u32, 4> = InlineBuf::new(0);
    for bit in mask.iter() {
        total = total.wrapping_add(bit);
        buf.push(bit);
    }
    for &v in &buf {
        total = total.wrapping_add(v);
    }
    let mut sink = VecSink { out: Vec::new() };
    let mut cb = |x: u32| x + 1;
    drive(&mut sink, &mut cb);
    for_each_val(&sink.out, |v| {
        total = total.wrapping_add(v);
    });
    let empty = BitMask::EMPTY;
    let table = FixedTable { slots: [empty.0 as u32; SLOT_COUNT] };
    if !items.is_empty() {
        let (ref a, ref b) = items[0];
        total = total.wrapping_add((a.len() + b.len()) as u32);
    }
    total.wrapping_add(table.slots[0]).wrapping_add(classify(TAG_ALPHA, Some(5)))
}
