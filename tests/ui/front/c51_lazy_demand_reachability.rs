// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/home" "%t/src"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" "%nanorust" "%t" "%rustc" | FileCheck "%s"
// CHECK: LAZY_DEMAND_SKIP_OK
// CHECK: LAZY_EXEC_BIT_IDENTICAL_OK
// CHECK: LAZY_DET_OK

#if 0
# PY_START
import os
import pathlib
import re
import subprocess
import sys

test_file = pathlib.Path(sys.argv[1]).resolve()
repo_root = test_file.parents[3]
nanorust = sys.argv[2]
root = pathlib.Path(sys.argv[3])
rustc_bin = sys.argv[4]
bd = pathlib.Path(nanorust).parent
td = bd.parent
nf = bd / "nanorust-front"

def run(cmd, env=None, check=True):
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise AssertionError(f"cmd failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}")
    return r

env = os.environ.copy()
if not nf.is_file():
    run(["cargo", "build", "--release", "--locked", "-j", "1", "-p", "nanorust-front-bin", "--manifest-path", str(repo_root / "Cargo.toml"), "--target-dir", str(td)], env=env)

sysroot_nrx = ""
nr_home = env.get("NANORUST_HOME", "")
if nr_home and pathlib.Path(nr_home).is_dir():
    for p in sorted(pathlib.Path(nr_home).rglob("*.nrx")):
        sysroot_nrx = str(p.parent)
        break
if not sysroot_nrx:
    default_base = pathlib.Path(env.get("HOME", "")) / ".nanorust" / "sysroot-export"
    if default_base.is_dir():
        dirs = sorted((p for p in default_base.iterdir() if p.is_dir() and any(p.glob("*.nrx"))), key=lambda p: p.stat().st_mtime)
        if dirs:
            sysroot_nrx = str(dirs[-1])
if not sysroot_nrx:
    (root / "seed" / "Cargo.toml").write_text('[package]\nname = "seed_c51_a"\nversion = "0.1.0"\nedition = "2024"\n')
    (root / "seed" / "src" / "main.rs").write_text('fn main() { println!("seed"); }\n')
    seed_env = env.copy()
    seed_env["NANORUST_HOME"] = str(root / "home")
    seed_env["NANORUST_BACKEND"] = str(bd / "librustc_codegen_nanorust.so")
    seed_env["NANORUST_BACKEND_BY_PATH"] = "1"
    seed_env["NANORUST_COLD_FRONT"] = "0"
    seed_env["CARGO_TARGET_DIR"] = str(root / "seed" / "target")
    seed_env["NANORUST_STORE"] = str(root / "seed" / "store")
    run([nanorust, "build", "--manifest-path", str(root / "seed" / "Cargo.toml")], env=seed_env)
    for p in sorted((root / "home").rglob("*.nrx")):
        sysroot_nrx = str(p.parent)
        break

assert sysroot_nrx, "failed to locate sysroot .nrx directory"

rustc_sysroot = run([rustc_bin, "--print", "sysroot"], env=env).stdout.strip()
std_libs = sorted((pathlib.Path(rustc_sysroot) / "lib" / "rustlib").glob("*/lib/libstd-*.so"))
assert std_libs, f"missing libstd.so under {rustc_sysroot}"
std_so = str(std_libs[0])
std_dir = str(std_libs[0].parent)

live_code = """
use core::sync::atomic::{AtomicU64, Ordering};

static DROP_COUNT: AtomicU64 = AtomicU64::new(0);

const fn make_seed() -> u64 {
    17 * 3 + 4
}

static BASE_SEED: u64 = make_seed();

trait Compute {
    fn compute(&self, x: u64) -> u64;
    fn tag(&self) -> u64 {
        7
    }
}

struct Linear {
    scale: u64,
    bias: u64,
}

impl Compute for Linear {
    fn compute(&self, x: u64) -> u64 {
        self.scale * x + self.bias
    }
    fn tag(&self) -> u64 {
        11
    }
}

struct Guard {
    bonus: u64,
}

impl Compute for Guard {
    fn compute(&self, x: u64) -> u64 {
        x + self.bonus
    }
    fn tag(&self) -> u64 {
        7
    }
}

impl Drop for Guard {
    fn drop(&mut self) {
        DROP_COUNT.fetch_add(self.bonus, Ordering::SeqCst);
    }
}

fn call_generic<T: Compute>(item: &T, x: u64) -> u64 {
    item.compute(x) + item.tag()
}

fn call_dyn_ref(item: &dyn Compute, x: u64) -> u64 {
    item.compute(x) + item.tag()
}

fn call_dyn_box(item: Box<dyn Compute>, x: u64) -> u64 {
    item.compute(x) + item.tag()
}

fn closure_helper(v: u64) -> u64 {
    v * 2 + 1
}

#[unsafe(no_mangle)]
pub extern "C" fn exported_root_fn(a: u64) -> u64 {
    a + 100
}

fn main() {
    let lin = Linear { scale: 3, bias: 5 };
    let r_gen = call_generic(&lin, 10);
    let r_dyn_ref = call_dyn_ref(&lin, 4);
    let r_dyn_box = {
        let g = Box::new(Guard { bonus: 9 });
        call_dyn_box(g, 20)
    };
    {
        let _local_guard = Guard { bonus: 13 };
    }
    let offset = BASE_SEED;
    let f = move |n: u64| closure_helper(n + offset);
    let r_cl = f(5);
    let drops = DROP_COUNT.load(Ordering::SeqCst);
    let exp = exported_root_fn(2);
    println!("OUT {} {} {} {} {} {}", r_gen, r_dyn_ref, r_dyn_box, r_cl, drops, exp);
}
"""

dead_code = """
mod dead_mod {
    pub struct UnusedBlob {
        pub a: u64,
        pub b: u64,
    }
    impl UnusedBlob {
        pub fn dead_method_1(&self) -> u64 { self.a + self.b }
        pub fn dead_method_2(&self) -> u64 { self.a * self.b }
        pub fn dead_method_3(&self) -> u64 { self.a ^ self.b }
        pub fn dead_method_4(&self) -> u64 { self.a.wrapping_sub(self.b) }
    }
    pub fn dead_unsupported_construct() -> u64 {
        let x: u64 = 1;
        unsafe {
            core::arch::asm!("nop");
        }
        x
    }
    pub fn dead_helper_a(x: u64) -> u64 { x + 1 }
    pub fn dead_helper_b(x: u64) -> u64 { dead_helper_a(x) + 2 }
    pub fn dead_helper_c(x: u64) -> u64 { dead_helper_b(x) + 3 }
    pub fn dead_helper_d(x: u64) -> u64 { dead_helper_c(x) + 4 }
    pub fn dead_helper_e(x: u64) -> u64 { dead_helper_d(x) + 5 }
}
"""

clean_rs = root / "src" / "clean.rs"
with_dead_rs = root / "src" / "with_dead.rs"
clean_rs.write_text(live_code)
with_dead_rs.write_text(live_code + dead_code)

eager_o = root / "eager.o"
lazy_o_t1 = root / "lazy_t1.o"
lazy_o_t4 = root / "lazy_t4.o"

r_eager = run([str(nf), "compile-crate", str(clean_rs), "--crate", "c51_demo", "--deps", sysroot_nrx, "--emit-obj", str(eager_o), "--strict"], env=env)

env_t1 = env.copy()
env_t1["NANORUST_MAX_THREADS"] = "1"
r_lazy_t1 = run([str(nf), "compile-crate", str(with_dead_rs), "--crate", "c51_demo", "--deps", sysroot_nrx, "--lazy", "--emit-obj", str(lazy_o_t1), "--strict"], env=env_t1)

env_t4 = env.copy()
env_t4["NANORUST_MAX_THREADS"] = "4"
r_lazy_t4 = run([str(nf), "compile-crate", str(with_dead_rs), "--crate", "c51_demo", "--deps", sysroot_nrx, "--lazy", "--emit-obj", str(lazy_o_t4), "--strict"], env=env_t4)

m = re.search(r"bodies=(\d+) checked=(\d+) lowered=(\d+).*sig_err=(\d+) refused=(\d+)", r_lazy_t1.stdout)
assert m, f"unexpected lazy output: {r_lazy_t1.stdout}"
bodies, checked, lowered, sig_err, refused = [int(x) for x in m.groups()]
assert sig_err == 0 and refused == 0, r_lazy_t1.stdout
assert bodies >= checked + 10, f"expected >=10 dead bodies skipped, got bodies={bodies} checked={checked}"
print("LAZY_DEMAND_SKIP_OK")

eager_bin = root / "eager_bin"
lazy_bin = root / "lazy_bin"
run(["cc", "-o", str(eager_bin), str(eager_o), std_so, f"-Wl,-rpath,{std_dir}", "-lm", "-ldl", "-lpthread", "-lc"], env=env)
run(["cc", "-o", str(lazy_bin), str(lazy_o_t1), std_so, f"-Wl,-rpath,{std_dir}", "-lm", "-ldl", "-lpthread", "-lc"], env=env)

out_eager = run([str(eager_bin)], env=env).stdout.strip()
out_lazy = run([str(lazy_bin)], env=env).stdout.strip()
assert out_eager == out_lazy, f"mismatch eager={out_eager!r} lazy={out_lazy!r}"
assert out_lazy == "OUT 46 28 36 121 22 102", f"unexpected output: {out_lazy!r}"
print("LAZY_EXEC_BIT_IDENTICAL_OK")

assert lazy_o_t1.read_bytes() == lazy_o_t4.read_bytes(), "lazy .o differed between 1 and 4 threads"
print("LAZY_DET_OK")
# PY_END
#endif
