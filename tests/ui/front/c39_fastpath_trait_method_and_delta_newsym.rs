// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/ws/extwrap/src" "%t.dir/ws/app/src" "%t.dir/home"
// RUN: python3 -c "import os, pathlib, subprocess, sys; q = chr(34); nl = chr(10); src = pathlib.Path(sys.argv[1]).read_text(); parts = src.split(nl + '// === ' + 'SPLIT ===' + nl); lib_src = nl.join(l for l in parts[1].splitlines() if not l.startswith('//')); app_src = nl.join(l for l in parts[2].splitlines() if not l.startswith('//')); ws, home, nanorust = pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3]), pathlib.Path(sys.argv[4]); backend = nanorust.parent / 'librustc_codegen_nanorust.so'; (ws / 'Cargo.toml').write_text(f'[workspace]{nl}members = [{q}extwrap{q}, {q}app{q}]{nl}resolver = {q}2{q}{nl}'); (ws / 'extwrap/Cargo.toml').write_text(f'[package]{nl}name = {q}extwrap{q}{nl}version = {q}0.1.0{q}{nl}edition = {q}2024{q}{nl}'); (ws / 'app/Cargo.toml').write_text(f'[package]{nl}name = {q}app{q}{nl}version = {q}0.1.0{q}{nl}edition = {q}2024{q}{nl}[dependencies]{nl}extwrap = {{ path = {q}../extwrap{q} }}{nl}'); (ws / 'extwrap/src/lib.rs').write_text(lib_src); app_rs = ws / 'app/src/main.rs'; app_rs.write_text(app_src); env = {**os.environ, 'NANORUST_HOME': str(home), 'NANORUST_BACKEND': str(backend), 'NANORUST_BACKEND_BY_PATH': '1', 'CARGO_BUILD_JOBS': '2', 'NANORUST_FASTPATH_TRACE': '1'}; exe = ws / 'target/debug/app'; r0 = subprocess.run([str(nanorust), 'build', '-p', 'app'], cwd=ws, env=env, capture_output=True, text=True); assert r0.returncode == 0, r0.stderr; print('INITIAL:', subprocess.check_output([str(exe)], text=True).strip()); app_rs.write_text(app_src.replace('let base: u64 = 100;', 'let base: u64 = std::hint::black_box(200u64);')); r1 = subprocess.run([str(nanorust), 'build', '-p', 'app'], cwd=ws, env=env, capture_output=True, text=True); assert r1.returncode == 0, r1.stderr; assert 'cross-cgu new symbol missing from link state' not in r1.stderr, r1.stderr; assert 'rustc-delta crate=app' in r1.stderr and 'live-patched' in r1.stderr, r1.stderr; print('DELTA_NEWSYM:', subprocess.check_output([str(exe)], text=True).strip()); app_rs.write_text(app_src.replace('let base: u64 = 100;', 'let base: u64 = std::hint::black_box(250u64);')); r1b = subprocess.run([str(nanorust), 'build', '-p', 'app'], cwd=ws, env=env, capture_output=True, text=True); assert r1b.returncode == 0, r1b.stderr; assert 'cross-cgu new symbol missing from link state' not in r1b.stderr, r1b.stderr; assert 'rustc-delta crate=app' in r1b.stderr and 'live-patched' in r1b.stderr, r1b.stderr; print('DELTA_FOLLOWUP:', subprocess.check_output([str(exe)], text=True).strip()); app_rs.write_text(app_src.replace('let base: u64 = 100;', 'let base: u64 = 300;')); r2 = subprocess.run([str(nanorust), 'build', '-p', 'app'], cwd=ws, env=env, capture_output=True, text=True); assert r2.returncode == 0, r2.stderr; assert 'rustc-delta' not in r2.stderr and 'rebuilt without cargo' in r2.stderr and 'live-patched' in r2.stderr, r2.stderr; print('INPROC_FASTPATH:', subprocess.check_output([str(exe)], text=True).strip()); app_rs.write_text(app_src.replace('let base: u64 = 100;', 'let base: u64 = 300; /* c39 same-line comment */')); r3 = subprocess.run([str(nanorust), 'build', '-p', 'app'], cwd=ws, env=env, capture_output=True, text=True); assert r3.returncode == 0, r3.stderr; assert ('comment-neutral' in r3.stderr or ('neutral no-op' in r3.stderr and 'live-patched 0 symbols, 0 bytes' in r3.stderr)) and 'rustc-delta' not in r3.stderr, r3.stderr; print('COMMENT_SAMELINE:', subprocess.check_output([str(exe)], text=True).strip()); app_rs.write_text(app_src.replace('let base: u64 = 100;', f'// c39 newline comment{nl}            let base: u64 = 300;')); r4 = subprocess.run([str(nanorust), 'build', '-p', 'app'], cwd=ws, env=env, capture_output=True, text=True); assert r4.returncode == 0, r4.stderr; assert ('comment-neutral' in r4.stderr or ('neutral no-op' in r4.stderr and 'live-patched 0 symbols, 0 bytes' in r4.stderr)) and 'rustc-delta' not in r4.stderr, r4.stderr; print('COMMENT_NEWLINE:', subprocess.check_output([str(exe)], text=True).strip())" "%s" "%t.dir/ws" "%t.dir/home" "%nanorust" | %FileCheck "%s"

// CHECK: INITIAL: err_sum=112
// CHECK: DELTA_NEWSYM: err_sum=212
// CHECK: DELTA_FOLLOWUP: err_sum=262
// CHECK: INPROC_FASTPATH: err_sum=312
// CHECK: COMMENT_SAMELINE: err_sum=312
// CHECK: COMMENT_NEWLINE: err_sum=312

// === SPLIT ===
use std::error::Error;
use std::fmt;
use std::ops::Deref;

#[derive(Debug)]
pub struct InnerErr {
    pub code: u8,
}

impl fmt::Display for InnerErr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "inner({})", self.code)
    }
}

impl Error for InnerErr {}

pub trait ExtLabel {
    fn label_tag(&self) -> u64;
}

impl ExtLabel for dyn Error + Send + Sync + 'static {
    fn label_tag(&self) -> u64 {
        7
    }
}

pub struct WrapErr {
    inner: Box<dyn Error + Send + Sync + 'static>,
}

impl WrapErr {
    pub fn new(code: u8) -> Self {
        Self {
            inner: Box::new(InnerErr { code }),
        }
    }

    pub fn chain(&self) -> Chain<'_> {
        Chain {
            cur: Some(&*self.inner),
        }
    }
}

impl Deref for WrapErr {
    type Target = dyn Error + Send + Sync + 'static;

    fn deref(&self) -> &Self::Target {
        &*self.inner
    }
}

pub struct Chain<'a> {
    cur: Option<&'a (dyn Error + 'static)>,
}

impl<'a> Iterator for Chain<'a> {
    type Item = &'a (dyn Error + 'static);

    fn next(&mut self) -> Option<Self::Item> {
        self.cur.take()
    }
}

pub type WrapResult<T, E = WrapErr> = Result<T, E>;
// === SPLIT ===
use extwrap::ExtLabel;
use std::process::ExitCode;

fn run_step(flag: bool) -> extwrap::WrapResult<u64> {
    if flag {
        Ok(10)
    } else {
        Err(extwrap::WrapErr::new(5))
    }
}

fn main() -> ExitCode {
    match run_step(false) {
        Ok(v) => {
            println!("ok={v}");
            ExitCode::from(0)
        }
        Err(err) => {
            let mut sum = err.label_tag();
            for cause in err.chain() {
                if let Some(ie) = cause.downcast_ref::<extwrap::InnerErr>() {
                    sum += u64::from(ie.code);
                }
            }
            let base: u64 = 100;
            println!("err_sum={}", sum + base);
            ExitCode::from(0)
        }
    }
}
