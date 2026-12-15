// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/cache"
// RUN: python3 -c "import os, re, subprocess, sys; rustc, backend, out_dir = sys.argv[1:4]; lib_path = os.path.join(out_dir, 'shiftlib.rs'); drv_path = os.path.join(out_dir, 'drv.rs'); lib_src = '\n'.join(['#[inline(never)]', 'pub fn panic_unwrap(x: Option<u32>) -> u32 {', '    x.unwrap()', '}', '#[inline(never)]', 'pub fn panic_assert(x: u32) -> u32 {', '    assert!(x > 0, \"must_be_pos\");', '    x + 1', '}', '#[inline(never)]', 'pub fn get_loc() -> &\'static core::panic::Location<\'static> {', '    core::panic::Location::caller()', '}']) + '\n'; drv_src = '\n'.join(['extern crate shiftlib;', 'fn catch_line(f: impl FnOnce() + std::panic::UnwindSafe) -> u32 {', '    use std::sync::{Arc, Mutex};', '    let hit = Arc::new(Mutex::new(0u32));', '    let slot = Arc::clone(&hit);', '    std::panic::set_hook(Box::new(move |info| {', '        if let Some(loc) = info.location() {', '            *slot.lock().unwrap() = loc.line();', '        }', '    }));', '    let _ = std::panic::catch_unwind(f);', '    let _ = std::panic::take_hook();', '    *hit.lock().unwrap()', '}', 'fn main() {', '    let l_loc = shiftlib::get_loc().line();', '    let l_unwrap = catch_line(|| { let _ = shiftlib::panic_unwrap(std::hint::black_box(None)); });', '    let l_assert = catch_line(|| { let _ = shiftlib::panic_assert(std::hint::black_box(0)); });', '    println!(\"lines loc={l_loc} unwrap={l_unwrap} assert={l_assert}\");', '}']) + '\n'; open(lib_path, 'w').write(lib_src); open(drv_path, 'w').write(drv_src); cache = os.path.join(out_dir, 'cache'); s1 = os.path.join(out_dir, 'stats1.txt'); s2 = os.path.join(out_dir, 'stats2.txt'); rlib1 = os.path.join(out_dir, 'libshiftlib1.rlib'); rlib2 = os.path.join(out_dir, 'libshiftlib2.rlib'); b1 = os.path.join(out_dir, 'bin1'); b2 = os.path.join(out_dir, 'bin2'); env1 = dict(os.environ, NANORUST_NO_FALLBACK='1', NANORUST_TIMING='1', NANORUST_FNCACHE=cache, NANORUST_FNCACHE_STATS=s1); subprocess.run([rustc, '--edition=2024', '--crate-type=rlib', '--crate-name=shiftlib', '-C', 'opt-level=2', backend, lib_path, '-o', rlib1], env=env1, capture_output=True, text=True, check=True); subprocess.run([rustc, '--edition=2024', '-C', 'opt-level=2', backend, '--extern', f'shiftlib={rlib1}', drv_path, '-o', b1], capture_output=True, text=True, check=True); out1 = subprocess.check_output([b1], text=True).strip(); open(lib_path, 'w').write('\n'*25 + lib_src); env2 = dict(os.environ, NANORUST_NO_FALLBACK='1', NANORUST_TIMING='1', NANORUST_FNCACHE=cache, NANORUST_FNCACHE_STATS=s2); r2 = subprocess.run([rustc, '--edition=2024', '--crate-type=rlib', '--crate-name=shiftlib', '-C', 'opt-level=2', backend, lib_path, '-o', rlib2], env=env2, capture_output=True, text=True, check=True); subprocess.run([rustc, '--edition=2024', '-C', 'opt-level=2', backend, '--extern', f'shiftlib={rlib2}', drv_path, '-o', b2], capture_output=True, text=True, check=True); out2 = subprocess.check_output([b2], text=True).strip(); st2 = open(s2).read(); m1 = dict(re.findall(r'(loc|unwrap|assert)=(\d+)', out1)); m2 = dict(re.findall(r'(loc|unwrap|assert)=(\d+)', out2)); assert int(m2['loc']) == int(m1['loc']) + 25 and int(m2['unwrap']) == int(m1['unwrap']) + 25 and int(m2['assert']) == int(m1['assert']) + 25, (out1, out2); hits2 = sum(int(x) for x in re.findall(r'hits=(\d+)', st2)); misses2 = sum(int(x) for x in re.findall(r'misses=(\d+)', st2)); preopt_m = re.search(r'preopt \((\d+) hits / (\d+) eligible', r2.stderr); assert misses2 == 0 and hits2 == 3, st2; assert preopt_m and int(preopt_m.group(1)) == 3 and int(preopt_m.group(2)) == 3, r2.stderr; print(f'lineshift_ok delta=25 hits={hits2} misses={misses2} preopt={preopt_m.group(1)}/{preopt_m.group(2)}')" %rustc %backend "%t.dir" > "%t.dir/all.txt"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 --test -C opt-level=0 -C prefer-dynamic %backend --emit=obj -o "%t.dir/fork_tests.o" "%s"
// RUN: python3 -c "import glob, os, subprocess, sys; d=os.path.dirname(sys.argv[1]); jit=os.path.join(d,'nanorust-jit'); sysroot=subprocess.check_output([sys.argv[2],'--print','sysroot'],text=True).strip(); libs=glob.glob(os.path.join(sysroot,'lib','rustlib','x86_64-unknown-linux-gnu','lib','libstd-*.so')) + glob.glob(os.path.join(sysroot,'lib','libstd-*.so')); assert libs, 'libstd.so not found'; rlibs=glob.glob(os.path.join(sysroot,'lib','rustlib','x86_64-unknown-linux-gnu','lib','libtest-*.rlib')) + glob.glob(os.path.join(sysroot,'lib','rustlib','x86_64-unknown-linux-gnu','lib','libgetopts-*.rlib')); env=dict(os.environ, NANORUST_JIT_FORK_TESTS='1'); [print(f'=== FORK_J{j} ===\n' + subprocess.run([jit,'run-tests',sys.argv[3],*rlibs,'--lib',libs[0],'--no-sysroot','--format','cargo','--all','--test-threads',str(j)], env=env, capture_output=True, text=True).stdout) for j in (1, 4)]" %nanorust %rustc "%t.dir/fork_tests.o" >> "%t.dir/all.txt"
// RUN: %FileCheck "%s" < "%t.dir/all.txt"

// CHECK: lineshift_ok delta=25 hits=3 misses=0 preopt=3/3
// CHECK: === FORK_J1 ===
// CHECK: test {{.*}}t01_mutates_global_atomic ... ok
// CHECK: test {{.*}}t02_sees_clean_global_atomic ... ok
// CHECK: test {{.*}}t03_aborts_child_process ... FAILED
// CHECK: test {{.*}}t04_runs_after_abort_and_passes ... ok
// CHECK: test {{.*}}t05_normal_panic_caught ... ok
// CHECK: test result: FAILED. 4 passed; 1 failed;
// CHECK: === FORK_J4 ===
// CHECK: test result: FAILED. 4 passed; 1 failed;

use std::sync::atomic::{AtomicUsize, Ordering};

static GLOBAL_STATE: AtomicUsize = AtomicUsize::new(0);

#[test]
fn t01_mutates_global_atomic() {
    let prev = GLOBAL_STATE.swap(999, Ordering::SeqCst);
    assert_eq!(prev, 0);
    assert_eq!(GLOBAL_STATE.load(Ordering::SeqCst), 999);
    unsafe {
        std::env::set_var("C38_FORK_POISON", "mutated");
    }
    assert_eq!(std::env::var("C38_FORK_POISON").as_deref(), Ok("mutated"));
}

#[test]
fn t02_sees_clean_global_atomic() {
    assert_eq!(GLOBAL_STATE.load(Ordering::SeqCst), 0);
    assert!(std::env::var("C38_FORK_POISON").is_err());
    GLOBAL_STATE.store(777, Ordering::SeqCst);
}

#[test]
fn t03_aborts_child_process() {
    GLOBAL_STATE.store(12345, Ordering::SeqCst);
    std::process::abort();
}

#[test]
fn t04_runs_after_abort_and_passes() {
    assert_eq!(GLOBAL_STATE.load(Ordering::SeqCst), 0);
    assert!(std::env::var("C38_FORK_POISON").is_err());
}

#[test]
#[should_panic(expected = "expected fork panic")]
fn t05_normal_panic_caught() {
    panic!("expected fork panic");
}
