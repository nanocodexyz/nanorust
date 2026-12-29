// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/provider/src"
// RUN: printf '[package]\nname="consumer"\nversion="0.1.0"\nedition="2024"\n[features]\ndefault=["local"]\nlocal=[]\n[dependencies]\nprovider={path="provider",features=["data","api"]}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2024"\n[features]\ndata=[]\napi=[]\nlocal=[]\n' > "%t.dir/provider/Cargo.toml"
// RUN: printf 'ABC' > "%t.dir/provider/bytes.bin"
// RUN: printf '#[cfg(feature="data")]\npub static BYTES: &[u8] = include_bytes!("../bytes.bin");\n#[cfg(feature="api")]\nmod ops;\n#[cfg(feature="api")]\npub use ops::send;\npub struct Counter(pub u32);\nimpl Counter { #[cfg(feature="api")] pub fn add(&mut self, values: impl Iterator<Item=(u32,u32)>) { for (a,b) in values { self.0 += a+b; } } }\n' > "%t.dir/provider/src/lib.rs"
// RUN: printf 'pub fn send<T: Fn(u32) -> u32>(f: T) -> u32 { let mut n = 2; #[cfg(feature="api")] { n += 3; } #[cfg(feature="local")] { n += 7; } f(n) }\n' > "%t.dir/provider/src/ops.rs"
// RUN: cp "%s" "%t.dir/src/main.rs"
// RUN: env PATH=/nonexistent NANORUST_HOME="%t.dir/home" %nanorust build -j 1 --manifest-path "%t.dir/Cargo.toml"
// RUN: "%t.dir/target/debug/consumer"
// RUN: echo ' ' >> "%t.dir/src/main.rs"
// RUN: env PATH=/nonexistent NANORUST_HOME="%t.dir/home" %nanorust build -j 1 --manifest-path "%t.dir/Cargo.toml"
// RUN: "%t.dir/target/debug/consumer"

fn main() {
    assert_eq!(provider::BYTES.len(), 3);
    assert_eq!(provider::BYTES[1], 66);
    let mut counter = provider::Counter(1);
    counter.add(std::iter::once((2, 4)));
    counter.add([(1, 2), (3, 5)].into_iter());
    assert_eq!(counter.0, 18);
    assert_eq!(provider::send(|n| n * 2), 10);
    assert!(cfg!(feature = "local"));
}
