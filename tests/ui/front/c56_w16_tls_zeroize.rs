// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c56_w16_tls_zeroize_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c56_w16_tls_zeroize_bin" | FileCheck "%s"
// CHECK: c56-w16-tls-zeroize-ok 14917 14

use std::fmt;
use std::marker::PhantomData;
use std::ops::{Deref, DerefMut};

trait SideData {
    fn tag() -> u32;
}

struct ClientData;
struct ServerData;

impl SideData for ClientData {
    fn tag() -> u32 {
        1
    }
}

impl SideData for ServerData {
    fn tag() -> u32 {
        2
    }
}

struct Common<D> {
    handshaking: bool,
    wrote: u32,
    side: D,
}

impl<D: SideData> Common<D> {
    fn is_handshaking(&self) -> bool {
        self.handshaking
    }

    fn write_tls(&mut self, out: &mut Vec<u8>) -> usize {
        self.wrote += 1;
        out.push(D::tag() as u8);
        out.len()
    }

    fn finish(&mut self) {
        self.handshaking = false;
    }
}

struct Client {
    common: Common<ClientData>,
}

struct Server {
    common: Common<ServerData>,
}

impl Deref for Client {
    type Target = Common<ClientData>;
    fn deref(&self) -> &Common<ClientData> {
        &self.common
    }
}

impl DerefMut for Client {
    fn deref_mut(&mut self) -> &mut Common<ClientData> {
        &mut self.common
    }
}

impl Deref for Server {
    type Target = Common<ServerData>;
    fn deref(&self) -> &Common<ServerData> {
        &self.common
    }
}

impl DerefMut for Server {
    fn deref_mut(&mut self) -> &mut Common<ServerData> {
        &mut self.common
    }
}

struct Stream<S, C> {
    io: S,
    session: C,
}

impl<S, C, D> Stream<S, C>
where
    S: Default,
    C: DerefMut + Deref<Target = Common<D>>,
    D: SideData,
{
    fn new(io: S, session: C) -> Self {
        Self { io, session }
    }

    fn drive(&mut self) -> u32 {
        let mut out = Vec::new();
        let mut rounds = 0;
        while self.session.is_handshaking() {
            self.session.write_tls(&mut out);
            self.session.finish();
            rounds += 1;
        }
        rounds + out.len() as u32
    }

    fn pass(&mut self) -> Pass<'_, S, C> {
        Pass::new(&mut self.io, &mut self.session)
    }
}

struct Pass<'a, S, C> {
    io: &'a mut S,
    session: &'a mut C,
}

impl<'a, S, C, D> Pass<'a, S, C>
where
    S: Default,
    C: DerefMut + Deref<Target = Common<D>>,
    D: SideData,
{
    fn new(io: &'a mut S, session: &'a mut C) -> Self {
        Self { io, session }
    }

    fn probe(&mut self) -> bool {
        self.session.is_handshaking()
    }
}

fn run_client() -> u32 {
    let session = Client { common: Common { handshaking: true, wrote: 0, side: ClientData } };
    let mut stream = Stream::new(0u8, session);
    stream.drive()
}

fn run_server() -> u32 {
    let session = Server { common: Common { handshaking: true, wrote: 0, side: ServerData } };
    let mut stream = Stream::new(0u8, session);
    let before = stream.pass().probe();
    stream.drive() + u32::from(before)
}

fn run_deref() -> bool {
    let total = run_client() * 10 + run_server();
    total == 23
}

const SHA256_BYTES: usize = 32;
const SHA384_BYTES: usize = 48;
const LIMIT: u64 = 1 << 24;
const KEY_128: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Scheme {
    P256,
    P384,
    Ed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AlgId(&'static [u8]);

mod alg_id {
    use super::AlgId;
    pub const ECDSA_P256: AlgId = AlgId(&[1, 2, 3]);
    pub const ECDSA_P384: AlgId = AlgId(&[4, 5]);
}

trait Sig: fmt::Debug + Sync {
    fn verify(&self, key: &[u8]) -> bool;
    fn key_id(&self) -> AlgId;
}

type Check = fn(&[u8]) -> Result<(), u8>;

struct Algorithm {
    name: &'static str,
    key: AlgId,
    check: Check,
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name)
    }
}

impl Sig for Algorithm {
    fn verify(&self, key: &[u8]) -> bool {
        (self.check)(key).is_ok()
    }

    fn key_id(&self) -> AlgId {
        self.key
    }
}

fn key_len(key: &[u8]) -> Result<usize, u8> {
    if key.is_empty() { Err(1) } else { Ok(key.len()) }
}

static ECDSA_A: &dyn Sig = &Algorithm {
    name: "ECDSA_A",
    key: alg_id::ECDSA_P256,
    check: |key| key_len(key)?.checked_sub(1).map(|_| ()).ok_or(2),
};

static ECDSA_B: &dyn Sig = &Algorithm {
    name: "ECDSA_B",
    key: alg_id::ECDSA_P384,
    check: |key| {
        key_len(key)?;
        Ok(())
    },
};

struct Supported {
    all: &'static [&'static dyn Sig],
    mapping: &'static [(Scheme, &'static [&'static dyn Sig])],
}

static ALGORITHMS: Supported = Supported {
    all: &[ECDSA_A, ECDSA_B],
    mapping: &[
        (Scheme::P256, &[ECDSA_A, ECDSA_B]),
        (Scheme::P384, &[ECDSA_B]),
        (Scheme::Ed, &[ECDSA_A]),
    ],
};

struct Sha256;
struct Sha384;

struct Hashing<H> {
    id: u8,
    output_bytes: usize,
    hash: PhantomData<fn() -> H>,
}

impl<H> Hashing<H> {
    const fn new(id: u8, output_bytes: usize) -> Self {
        Self {
            id,
            output_bytes,
            hash: PhantomData,
        }
    }
}

trait HashAlg: Sync {
    fn id(&self) -> u8;
    fn len(&self) -> usize;
}

impl<H> HashAlg for Hashing<H> {
    fn id(&self) -> u8 {
        self.id
    }
    fn len(&self) -> usize {
        self.output_bytes
    }
}

static SHA256: Hashing<Sha256> = Hashing::new(4, SHA256_BYTES);
static SHA384: Hashing<Sha384> = Hashing::new(5, SHA384_BYTES);

struct Hmacing<H> {
    output_bytes: usize,
    hash: PhantomData<fn() -> H>,
}

impl<H> Hmacing<H> {
    const fn new(output_bytes: usize) -> Self {
        Self {
            output_bytes,
            hash: PhantomData,
        }
    }
}

trait Hmac: Sync {
    fn out(&self) -> usize;
}

impl<H> Hmac for Hmacing<H> {
    fn out(&self) -> usize {
        self.output_bytes
    }
}

static HMAC_SHA256: Hmacing<Sha256> = Hmacing::new(SHA256_BYTES);
static HMAC_SHA384: Hmacing<Sha384> = Hmacing::new(SHA384_BYTES);

struct Hkdf(&'static dyn Hmac);

trait Aead: Sync {
    fn key_bytes(&self) -> usize;
}

struct AesGcm(usize);
struct Chacha;

impl Aead for AesGcm {
    fn key_bytes(&self) -> usize {
        self.0
    }
}

impl Aead for Chacha {
    fn key_bytes(&self) -> usize {
        32
    }
}

struct SuiteCommon {
    suite: u16,
    hash_provider: &'static dyn HashAlg,
    limit: u64,
}

struct Tls13 {
    common: SuiteCommon,
    hkdf: &'static Hkdf,
    aead: &'static dyn Aead,
    quic: Option<u8>,
}

enum Suite {
    Tls13(&'static Tls13),
}

static ALL: &[Suite] = &[SUITE_A, SUITE_B, SUITE_C];

const SUITE_A: Suite = Suite::Tls13(&Tls13 {
    common: SuiteCommon {
        suite: 0x1301,
        hash_provider: &SHA256,
        limit: LIMIT,
    },
    hkdf: &Hkdf(&HMAC_SHA256),
    aead: &AesGcm(KEY_128),
    quic: None,
});

const SUITE_B: Suite = Suite::Tls13(&Tls13 {
    common: SuiteCommon {
        suite: 0x1302,
        hash_provider: &SHA384,
        limit: LIMIT,
    },
    hkdf: &Hkdf(&HMAC_SHA384),
    aead: &AesGcm(32),
    quic: None,
});

const SUITE_C: Suite = Suite::Tls13(&Tls13 {
    common: SuiteCommon {
        suite: 0x1303,
        hash_provider: &SHA256,
        limit: u64::MAX,
    },
    hkdf: &Hkdf(&HMAC_SHA256),
    aead: &Chacha,
    quic: None,
});

struct Provider {
    suites: Vec<&'static Suite>,
    algorithms: &'static Supported,
}

fn provider() -> Provider {
    Provider {
        suites: ALL.iter().collect(),
        algorithms: &ALGORITHMS,
    }
}

fn run_prov() -> (usize, usize) {
    let p = provider();
    let mut total = 0usize;
    for suite in &p.suites {
        let Suite::Tls13(s) = suite;
        total += s.common.suite as usize + s.common.hash_provider.len() + s.hkdf.0.out() + s.aead.key_bytes();
        total += usize::from(s.common.limit == LIMIT);
        total += s.quic.map_or(0, usize::from) + s.common.hash_provider.id() as usize;
    }
    let mut verified = 0usize;
    for alg in p.algorithms.all {
        verified += usize::from(alg.verify(&[9, 9])) + alg.key_id().0.len();
    }
    for (scheme, algs) in p.algorithms.mapping {
        verified += algs.len() * (*scheme as usize + 1);
    }
    (total, verified)
}

fn main() {
    let (total, verified) = run_prov();
    if run_deref() {
        println!("c56-w16-tls-zeroize-ok {total} {verified}");
    } else {
        println!("bad");
    }
}
