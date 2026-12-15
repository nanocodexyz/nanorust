// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 --test -C opt-level=0 -C prefer-dynamic %backend --emit=obj -o "%t.dir/tests.o" "%s"
// RUN: python3 -c "import glob, os, subprocess, sys; d=os.path.dirname(sys.argv[1]); jit=os.path.join(d,'nanorust-jit'); sysroot=subprocess.check_output([sys.argv[2],'--print','sysroot'],text=True).strip(); libs=glob.glob(os.path.join(sysroot,'lib','rustlib','x86_64-unknown-linux-gnu','lib','libstd-*.so')) + glob.glob(os.path.join(sysroot,'lib','libstd-*.so')); assert libs, 'libstd.so not found'; rlibs=glob.glob(os.path.join(sysroot,'lib','rustlib','x86_64-unknown-linux-gnu','lib','libtest-*.rlib')) + glob.glob(os.path.join(sysroot,'lib','rustlib','x86_64-unknown-linux-gnu','lib','libgetopts-*.rlib')); cmd=[jit,'run-tests',sys.argv[3],*rlibs,'--lib',libs[0],'--no-sysroot','--format','cargo','--all','--test-threads','4']; [print(subprocess.check_output(cmd,text=True)) for _ in range(3)]" %nanorust %rustc "%t.dir/tests.o" | %FileCheck "%s"

// CHECK: test result: ok. 12 passed; 0 failed;
// CHECK: test result: ok. 12 passed; 0 failed;
// CHECK: test result: ok. 12 passed; 0 failed;

use std::collections::HashMap;
use std::collections::hash_map::RandomState;
use std::hash::{BuildHasher, Hasher};
use std::time::Duration;

fn probe(seed: u64) -> u64 {
    std::thread::sleep(Duration::from_millis(2));
    let mut map: HashMap<u64, u64, RandomState> = HashMap::with_hasher(RandomState::new());
    for i in 0..32u64 {
        map.insert(seed.wrapping_add(i), i * 3 + 1);
    }
    let state = RandomState::new();
    let mut h = state.build_hasher();
    h.write_u64(map.values().sum::<u64>());
    h.finish()
}

#[test] fn ext_tls_worker_01() { assert_ne!(probe(1), 0); }
#[test] fn ext_tls_worker_02() { assert_ne!(probe(2), 0); }
#[test] fn ext_tls_worker_03() { assert_ne!(probe(3), 0); }
#[test] fn ext_tls_worker_04() { assert_ne!(probe(4), 0); }
#[test] fn ext_tls_worker_05() { assert_ne!(probe(5), 0); }
#[test] fn ext_tls_worker_06() { assert_ne!(probe(6), 0); }
#[test] fn ext_tls_worker_07() { assert_ne!(probe(7), 0); }
#[test] fn ext_tls_worker_08() { assert_ne!(probe(8), 0); }
#[test] fn ext_tls_worker_09() { assert_ne!(probe(9), 0); }
#[test] fn ext_tls_worker_10() { assert_ne!(probe(10), 0); }
#[test] fn ext_tls_worker_11() { assert_ne!(probe(11), 0); }
#[test] fn ext_tls_worker_12() { assert_ne!(probe(12), 0); }
