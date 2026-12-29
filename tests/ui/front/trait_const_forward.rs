// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="trait_const_forward"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/trait_const_forward" | %FileCheck "%s" --match-full-lines
// CHECK: 3
// RUN: sed 's/read::<N>/read::<u32>/' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | grep -F "wrong kind of generic argument for method"
// RUN: sed 's/read::<N>/read::<N, 1>/' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | grep -F "method turbofish"
// RUN: sed 's/read::<N>/read::<true>/' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | grep -F "mismatched types: expected usize, found bool"

trait Sample: Copy {
    type Input;
    fn read<const N: usize>(input: &Self::Input) -> Self;
}

impl Sample for u32 {
    type Input = [u32; 4];
    fn read<const N: usize>(input: &Self::Input) -> u32 {
        input[N]
    }
}

fn select<T: Sample, const N: usize>(input: &T::Input) -> T {
    T::read::<N>(input)
}

fn main() {
    let value = select::<u32, 2>(&[1, 2, 3, 4]);
    println!("{}", value);
}
