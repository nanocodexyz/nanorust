// UNSUPPORTED: darwin
// RUN: rm -rf "%t" && mkdir -p "%t/shim" "%t/pie" "%t/nopie" "%t/unwind"
// RUN: python3 -c "import sys; s=open(sys.argv[1]).read().split('# PY_START\n',1)[1].split('# PY_END',1)[0]; exec(compile(s, sys.argv[1], 'exec'))" "%s" "%backend" "%t" "%rustc" | FileCheck "%s"
// CHECK: PIE_INPLACE_PATCH_OK
// CHECK: NOPIE_INPLACE_PATCH_OK
// CHECK: UNWIND_INPLACE_PATCH_OK
// CHECK: FALLBACK_FULL_LINK_OK

#if 0
# PY_START
import os
import pathlib
import subprocess
import sys

backend_arg = sys.argv[2]
root = pathlib.Path(sys.argv[3])
bd = pathlib.Path(backend_arg.split("=", 1)[1]).parent
ld_bin = bd / "nanorust-ld"
assert ld_bin.is_file(), f"missing {ld_bin}"

shim = root / "shim"
ld_mold = shim / "ld.mold"
if not ld_mold.exists():
    os.symlink(str(ld_bin), str(ld_mold))

def run(cmd, env=None, check=True):
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise AssertionError(f"cmd failed ({r.returncode}): {cmd}\nstdout:\n{r.stdout}\nstderr:\n{r.stderr}")
    return r

unchanged_c = """
#include <stdint.h>
#include <stdio.h>

extern int64_t hot_calc(int64_t x);
extern int64_t hot_other(int64_t x);
extern const char* hot_tag(void);
extern int64_t hot_get_global(void);
extern int64_t (*hot_get_fp(void))(int64_t);

int64_t unchanged_scale = 7;

__attribute__((noinline))
int64_t unchanged_helper(int64_t x) {
    return x * unchanged_scale + 3;
}

__attribute__((noinline))
int64_t call_via_fp(int64_t (*fn)(int64_t), int64_t x) {
    return fn(x);
}

int main(void) {
    int64_t (*fp_direct)(int64_t) = &hot_calc;
    int64_t (*fp_from_hot)(int64_t) = hot_get_fp();
    int fp_eq = (fp_direct == fp_from_hot) ? 1 : 0;
    int64_t a = hot_calc(10);
    int64_t b = call_via_fp(fp_direct, 10);
    int64_t c = hot_other(5);
    int64_t g = hot_get_global();
    printf("v=%lld,%lld,%lld,%lld,fp=%d,tag=%s\\n",
           (long long)a, (long long)b, (long long)c, (long long)g, fp_eq, hot_tag());
    return 0;
}
"""

def make_hot_c(ver, extra_ctor=False):
    funcs = []
    for i in range(40):
        funcs.append(f"__attribute__((noinline)) int64_t hot_keep_{i}(int64_t x) {{ return x + {i * 3 + 1}; }}\n")
    ctor = ""
    if extra_ctor:
        ctor = "__attribute__((constructor)) static void c52_ctor(void) { hot_global += 100; }\n"
    if ver == 1:
        body = "return unchanged_helper(x) + hot_keep_1(x) + 1;"
        other = "return hot_keep_2(x);"
        tag = "v1"
    elif ver == 2:
        body = (
            "int64_t acc = unchanged_helper(x);\n"
            "for (int i = 0; i < 4; i++) { acc += hot_keep_1(x + i); }\n"
            "return acc + hot_global + 9;"
        )
        other = "return hot_keep_2(x);"
        tag = "v2"
    else:
        body = "return unchanged_helper(x) + hot_global + 50;"
        other = "return hot_keep_3(x) * 2;"
        tag = "v3"
    return f"""
#include <stdint.h>
extern int64_t unchanged_helper(int64_t x);
int64_t hot_global = {ver * 10};
{"".join(funcs)}
__attribute__((noinline)) int64_t hot_calc(int64_t x) {{
    {body}
}}
__attribute__((noinline)) int64_t hot_other(int64_t x) {{
    {other}
}}
__attribute__((noinline)) const char* hot_tag(void) {{
    return "{tag}";
}}
__attribute__((noinline)) int64_t hot_get_global(void) {{
    return hot_global;
}}
__attribute__((noinline)) int64_t (*hot_get_fp(void))(int64_t) {{
    return &hot_calc;
}}
{ctor}
"""

def test_mode(workdir, pie):
    env = os.environ.copy()
    env["NANORUST_LD_STRICT"] = "1"
    env["NANORUST_LD_STATS"] = "1"
    env["NANORUST_LD_INCREMENTAL"] = "1"
    cc_flags = ["-O1", "-ffunction-sections", "-fdata-sections"]
    if pie:
        cc_flags.append("-fPIE")
        ld_flags = ["-pie", "-fuse-ld=mold", f"-B{shim}", "-Wl,--threads=2"]
    else:
        cc_flags.append("-fno-PIE")
        ld_flags = ["-no-pie", "-fuse-ld=mold", f"-B{shim}", "-Wl,--threads=2"]

    unchanged_src = workdir / "unchanged.c"
    unchanged_obj = workdir / "unchanged.o"
    hot_src = workdir / "hot.c"
    hot_obj = workdir / "hot.o"
    exe = workdir / "app"

    unchanged_src.write_text(unchanged_c)
    run(["cc", *cc_flags, "-c", str(unchanged_src), "-o", str(unchanged_obj)], env=env)

    hot_src.write_text(make_hot_c(1))
    run(["cc", *cc_flags, "-c", str(hot_src), "-o", str(hot_obj)], env=env)
    r1 = run(["cc", *ld_flags, str(unchanged_obj), str(hot_obj), "-o", str(exe)], env=env)
    assert "nanorust-ld total_ms=" in r1.stderr, f"expected full cold link: {r1.stderr}"
    out1 = run([str(exe)], env=env).stdout.strip()
    assert out1 == "v=88,88,12,10,fp=1,tag=v1", f"unexpected v1: {out1}"

    hot_src.write_text(make_hot_c(2))
    run(["cc", *cc_flags, "-c", str(hot_src), "-o", str(hot_obj)], env=env)
    r2 = run(["cc", *ld_flags, str(unchanged_obj), str(hot_obj), "-o", str(exe)], env=env)
    assert "nanorust-ld patched objects=1 " in r2.stderr, f"expected in-place patch on v2: {r2.stderr}"
    out2 = run([str(exe)], env=env).stdout.strip()
    assert out2 == "v=164,164,12,20,fp=1,tag=v2", f"unexpected v2: {out2}"

    hot_src.write_text(make_hot_c(3))
    run(["cc", *cc_flags, "-c", str(hot_src), "-o", str(hot_obj)], env=env)
    r3 = run(["cc", *ld_flags, str(unchanged_obj), str(hot_obj), "-o", str(exe)], env=env)
    assert "nanorust-ld patched objects=1 " in r3.stderr, f"expected in-place patch on v3: {r3.stderr}"
    out3 = run([str(exe)], env=env).stdout.strip()
    assert out3 == "v=153,153,30,30,fp=1,tag=v3", f"unexpected v3: {out3}"

    if pie:
        hot_src.write_text(make_hot_c(3, extra_ctor=True))
        run(["cc", *cc_flags, "-c", str(hot_src), "-o", str(hot_obj)], env=env)
        r4 = run(["cc", *ld_flags, str(unchanged_obj), str(hot_obj), "-o", str(exe)], env=env)
        assert "nanorust-ld total_ms=" in r4.stderr and "full link:" in r4.stderr, f"expected clean fallback to full link on constructor change: {r4.stderr}"
        out4 = run([str(exe)], env=env).stdout.strip()
        assert out4 == "v=253,253,30,130,fp=1,tag=v3", f"unexpected v4: {out4}"

rustc_bin = sys.argv[4]
test_mode(root / "pie", True)
print("PIE_INPLACE_PATCH_OK")
test_mode(root / "nopie", False)
print("NOPIE_INPLACE_PATCH_OK")

u_dir = root / "unwind"
sysroot = run([rustc_bin, "--print", "sysroot"]).stdout.strip()
std_libs = sorted((pathlib.Path(sysroot) / "lib" / "rustlib").glob("*/lib/libstd-*.so"))
assert std_libs, f"missing libstd.so under {sysroot}"
std_so = str(std_libs[0])
std_dir = str(std_libs[0].parent)
(u_dir / "host.rs").write_text(
    'unsafe extern "C-unwind" { fn hot_rust_fn(flag: i32) -> i64; }\n'
    'fn main() {\n'
    '    let ok = unsafe { hot_rust_fn(0) };\n'
    '    let caught = std::panic::catch_unwind(|| unsafe { hot_rust_fn(1) }).is_err();\n'
    '    println!("U={ok},{caught}");\n'
    '}\n'
)
(u_dir / "hot1.rs").write_text(
    '#[unsafe(no_mangle)] #[inline(never)]\n'
    'pub extern "C-unwind" fn hot_rust_fn(flag: i32) -> i64 {\n'
    '    if flag != 0 { panic!("u1"); }\n'
    '    101\n'
    '}\n'
)
(u_dir / "hot2.rs").write_text(
    '#[unsafe(no_mangle)] #[inline(never)]\n'
    'pub extern "C-unwind" fn hot_rust_fn(flag: i32) -> i64 {\n'
    '    let mut s = 0i64;\n'
    '    for i in 0..8 { s += i * 3; }\n'
    '    if flag != 0 { panic!("u2 {s}"); }\n'
    '    s + 202\n'
    '}\n'
)
u_env = os.environ.copy()
u_env["NANORUST_LD_STRICT"] = "1"
u_env["NANORUST_LD_STATS"] = "1"
u_env["NANORUST_LD_INCREMENTAL"] = "1"
run([rustc_bin, "--edition=2024", "-C", "opt-level=1", "-C", "prefer-dynamic", "--emit=obj", "-o", str(u_dir / "host.o"), str(u_dir / "host.rs")], env=u_env)
run([rustc_bin, "--edition=2024", "-C", "opt-level=1", "-C", "prefer-dynamic", "--crate-type=lib", "--emit=obj", "-o", str(u_dir / "hot.o"), str(u_dir / "hot1.rs")], env=u_env)
u_exe = u_dir / "uapp"
u_cmd = ["cc", "-pie", "-fuse-ld=mold", f"-B{shim}", "-Wl,--threads=2", str(u_dir / "host.o"), str(u_dir / "hot.o"), std_so, f"-Wl,-rpath,{std_dir}", "-lm", "-ldl", "-lpthread", "-lc", "-o", str(u_exe)]
ru1 = run(u_cmd, env=u_env)
assert "nanorust-ld total_ms=" in ru1.stderr, ru1.stderr
assert run([str(u_exe)], env=u_env).stdout.strip() == "U=101,true"
run([rustc_bin, "--edition=2024", "-C", "opt-level=1", "-C", "prefer-dynamic", "--crate-type=lib", "--emit=obj", "-o", str(u_dir / "hot.o"), str(u_dir / "hot2.rs")], env=u_env)
ru2 = run(u_cmd, env=u_env)
assert "nanorust-ld patched objects=1 " in ru2.stderr, ru2.stderr
assert run([str(u_exe)], env=u_env).stdout.strip() == "U=286,true"
print("UNWIND_INPLACE_PATCH_OK")
print("FALLBACK_FULL_LINK_OK")
# PY_END
#endif
