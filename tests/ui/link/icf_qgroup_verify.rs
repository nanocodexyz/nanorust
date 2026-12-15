// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--icf=none -o "%t.noicf" "%s"
// RUN: "%t.noicf" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--icf=all -o "%t.icf" "%s"
// RUN: "%t.icf" | %FileCheck "%s"
// RUN: python3 -c "import subprocess, sys; parse=lambda p: {ln.split()[-1]: int(ln.split()[1],16) for ln in subprocess.check_output(['readelf','-sW',p],text=True).splitlines() if len(ln.split())>=8 and ln.split()[-1].startswith('icf_test_long_symbol_name_')}; noicf=parse(sys.argv[1]); icf=parse(sys.argv[2]); assert len(noicf)==9 and len(set(noicf.values()))==9, noicf; same_a=[k for k in icf if '_same_' in k]; call_a=[k for k in icf if '_caller_' in k and not k.endswith('_diff')]; assert len(set(icf[k] for k in same_a))==1 and len(same_a)>=1, icf; assert len(set(icf[k] for k in call_a))==1 and len(call_a)>=1, icf; assert 'icf_test_long_symbol_name_caller_diff' in icf and 'icf_test_long_symbol_name_other_leaf' in icf, icf; assert icf[call_a[0]]!=icf['icf_test_long_symbol_name_caller_diff'], icf; assert len(set(icf.values()))==4, icf" "%t.noicf" "%t.icf"

// CHECK: sum=161 diff=53

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn icf_test_long_symbol_name_same_a(x: u64) -> u64 {
    x.wrapping_mul(3).wrapping_add(7)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn icf_test_long_symbol_name_same_b(x: u64) -> u64 {
    x.wrapping_mul(3).wrapping_add(7)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn icf_test_long_symbol_name_same_c(x: u64) -> u64 {
    x.wrapping_mul(3).wrapping_add(7)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn icf_test_long_symbol_name_same_d(x: u64) -> u64 {
    x.wrapping_mul(3).wrapping_add(7)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn icf_test_long_symbol_name_other_leaf(x: u64) -> u64 {
    x.wrapping_mul(5).wrapping_add(11)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn icf_test_long_symbol_name_caller_a(x: u64) -> u64 {
    icf_test_long_symbol_name_same_a(x).wrapping_add(1)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn icf_test_long_symbol_name_caller_b(x: u64) -> u64 {
    icf_test_long_symbol_name_same_b(x).wrapping_add(1)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn icf_test_long_symbol_name_caller_c(x: u64) -> u64 {
    icf_test_long_symbol_name_same_c(x).wrapping_add(1)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn icf_test_long_symbol_name_caller_diff(x: u64) -> u64 {
    icf_test_long_symbol_name_other_leaf(x).wrapping_add(1)
}

fn main() {
    let x = core::hint::black_box(10u64);
    let s = icf_test_long_symbol_name_caller_a(x)
        + icf_test_long_symbol_name_caller_b(x)
        + icf_test_long_symbol_name_caller_c(x)
        + icf_test_long_symbol_name_same_d(x)
        + icf_test_long_symbol_name_same_a(1);
    let d = icf_test_long_symbol_name_caller_diff(x) - 9;
    println!("sum={s} diff={d}");
}
