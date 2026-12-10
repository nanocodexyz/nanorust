// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/crate/src" "%t.dir/home"
// RUN: printf '[package]\nname = "macro_fn_same_name"\nversion = "0.1.0"\nedition = "2021"\n' > "%t.dir/crate/Cargo.toml"
// RUN: printf 'mod utils;\nfn main() { let s = utils::signature("transfer", "address,uint256"); let v = utils::same_name(5); println!("{s} {v}"); }\n' > "%t.dir/crate/src/main.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/crate/src/utils.rs"
// RUN: cargo generate-lockfile --offline --manifest-path "%t.dir/crate/Cargo.toml" 2>/dev/null
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 "$bin_dir/nanorust" build' _ %nanorust-ir "%t.dir"
// RUN: "%t.dir/crate/target/debug/macro_fn_same_name" | %FileCheck "%s" --check-prefix=BEFORE
// RUN: python3 -c "p='%t.dir/crate/src/utils.rs'; s=open(p).read(); open(p,'w').write(s.replace('_v1', '_v2'))"
// RUN: sh -c 'bin_dir="$(dirname "$1")"; cd "$2/crate" && env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bin_dir/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_FASTPATH_TRACE=1 "$bin_dir/nanorust" build 2>&1' _ %nanorust-ir "%t.dir" | %FileCheck "%s" --check-prefix=FASTPATH
// RUN: "%t.dir/crate/target/debug/macro_fn_same_name" | %FileCheck "%s" --check-prefix=AFTER

macro_rules! params_abi_tuple {
    ($v:expr, $out:expr) => {
        $out.push_str("(");
        $out.push_str($v);
        $out.push_str(")");
    };
}

pub(crate) fn signature(name: &str, input: &str) -> String {
    let mut sig = String::with_capacity(name.len() + input.len() + 6);
    sig.push_str(name);
    sig.push_str("_v1");
    params_abi_tuple(input, &mut sig);
    sig
}

pub(crate) fn params_abi_tuple(input: &str, s: &mut String) {
    params_abi_tuple!(input, s);
}

pub mod same_name {
    pub fn helper(x: i32) -> i32 {
        x + 1
    }
}

pub(crate) fn same_name(x: i32) -> i32 {
    same_name::helper(x) * 2
}

// BEFORE: transfer_v1(address,uint256) 12
// FASTPATH: rebuilt without cargo
// AFTER: transfer_v2(address,uint256) 12
