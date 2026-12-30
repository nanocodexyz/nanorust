// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate c56_w13_tls_and_ui --edition 2015 --strict --emit-ir "$2/out.ir"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/out.ir"
// CHECK-DAG: "c56_w13_tls_and_ui::version::read"
// CHECK-DAG: "c56_w13_tls_and_ui::channel::read"
// CHECK-DAG: "c56_w13_tls_and_ui::p256_key"
// CHECK-DAG: "c56_w13_tls_and_ui::wrapped"

pub fn get_version_and_date() -> Option<(Option<u32>, Option<u32>)> {
    Some((Some(7), None))
}

pub mod version {
    pub fn read() -> Option<u32> {
        ::get_version_and_date().and_then(|(version, _)| version)
    }
}

pub mod channel {
    pub fn read() -> Option<u32> {
        ::get_version_and_date().and_then(|(version, _)| version).map(|version| version + 1)
    }
}

pub trait Curve {
    type PublicKey;
}

pub struct P256;

pub struct Pk(pub u8);

impl Curve for P256 {
    type PublicKey = Pk;
}

pub struct VerifyingKey<C: Curve> {
    pub public_key: C::PublicKey,
}

pub fn decode(bytes: &[u8]) -> Result<Pk, u8> {
    if bytes.is_empty() { Err(1) } else { Ok(Pk(bytes[0])) }
}

pub fn p256_key(bytes: &[u8]) -> Result<VerifyingKey<P256>, u8> {
    decode(bytes).map(|public_key| VerifyingKey { public_key })
}

pub fn wrapped(bytes: &[u8]) -> Option<VerifyingKey<P256>> {
    match decode(bytes) {
        Ok(public_key) => Some(VerifyingKey { public_key }),
        Err(_) => None,
    }
}
