// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/app/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c52_front_derive_alloy_rlp_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c52_front_derive_alloy_rlp_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c52_front_derive_alloy_rlp_bin" | FileCheck "%s"
// CHECK: c52-derive-alloy-rlp-ok

pub mod alloy_rlp {
    #[derive(Debug, PartialEq, Eq)]
    pub enum Error {
        InputTooShort,
        UnexpectedString,
        UnexpectedLength,
        ListLengthMismatch { expected: usize, got: usize },
        Custom(&'static str),
    }

    pub type Result<T> = core::result::Result<T, Error>;

    pub trait BufMut {
        fn put_u8(&mut self, n: u8);
        fn put_slice(&mut self, src: &[u8]);
    }

    impl BufMut for Vec<u8> {
        fn put_u8(&mut self, n: u8) {
            self.push(n);
        }
        fn put_slice(&mut self, src: &[u8]) {
            self.extend_from_slice(src);
        }
    }

    pub struct Header {
        pub list: bool,
        pub payload_length: usize,
    }

    impl Header {
        pub fn length(&self) -> usize {
            if self.payload_length < 56 {
                1
            } else {
                1 + len_bytes(self.payload_length)
            }
        }

        pub fn encode(&self, out: &mut dyn BufMut) {
            let base: u8 = if self.list { 0xc0 } else { 0x80 };
            if self.payload_length < 56 {
                out.put_u8(base + self.payload_length as u8);
            } else {
                let be = self.payload_length.to_be_bytes();
                let start = be.iter().position(|&b| b != 0).unwrap_or(be.len() - 1);
                let len_of_len = be.len() - start;
                out.put_u8(base + 55 + len_of_len as u8);
                out.put_slice(&be[start..]);
            }
        }

        pub fn decode(buf: &mut &[u8]) -> Result<Self> {
            if buf.is_empty() {
                return Err(Error::InputTooShort);
            }
            let b = buf[0];
            if b < 0x80 {
                Ok(Header { list: false, payload_length: 1 })
            } else if b < 0xb8 {
                *buf = &buf[1..];
                Ok(Header { list: false, payload_length: (b - 0x80) as usize })
            } else if b < 0xc0 {
                let len_of_len = (b - 0xb7) as usize;
                if buf.len() < 1 + len_of_len {
                    return Err(Error::InputTooShort);
                }
                let mut payload_length = 0usize;
                for &x in &buf[1..1 + len_of_len] {
                    payload_length = (payload_length << 8) | (x as usize);
                }
                *buf = &buf[1 + len_of_len..];
                Ok(Header { list: false, payload_length })
            } else if b < 0xf8 {
                *buf = &buf[1..];
                Ok(Header { list: true, payload_length: (b - 0xc0) as usize })
            } else {
                let len_of_len = (b - 0xf7) as usize;
                if buf.len() < 1 + len_of_len {
                    return Err(Error::InputTooShort);
                }
                let mut payload_length = 0usize;
                for &x in &buf[1..1 + len_of_len] {
                    payload_length = (payload_length << 8) | (x as usize);
                }
                *buf = &buf[1 + len_of_len..];
                Ok(Header { list: true, payload_length })
            }
        }
    }

    fn len_bytes(n: usize) -> usize {
        let be = n.to_be_bytes();
        let start = be.iter().position(|&b| b != 0).unwrap_or(be.len() - 1);
        be.len() - start
    }

    pub trait Encodable {
        fn encode(&self, out: &mut dyn BufMut);
        fn length(&self) -> usize;
    }

    pub trait Decodable: Sized {
        fn decode(buf: &mut &[u8]) -> Result<Self>;
    }

    impl Encodable for u64 {
        fn encode(&self, out: &mut dyn BufMut) {
            if *self == 0 {
                out.put_u8(0x80);
            } else if *self < 0x80 {
                out.put_u8(*self as u8);
            } else {
                let be = self.to_be_bytes();
                let start = be.iter().position(|&b| b != 0).unwrap_or(be.len() - 1);
                let sl = &be[start..];
                Header { list: false, payload_length: sl.len() }.encode(out);
                out.put_slice(sl);
            }
        }
        fn length(&self) -> usize {
            if *self < 0x80 {
                1
            } else {
                let n = len_bytes(*self as usize);
                1 + n
            }
        }
    }

    impl Decodable for u64 {
        fn decode(buf: &mut &[u8]) -> Result<Self> {
            if buf.is_empty() {
                return Err(Error::InputTooShort);
            }
            if buf[0] < 0x80 {
                let v = buf[0] as u64;
                *buf = &buf[1..];
                return Ok(v);
            }
            let h = Header::decode(buf)?;
            if h.list || buf.len() < h.payload_length {
                return Err(Error::InputTooShort);
            }
            let mut val = 0u64;
            for &x in &buf[..h.payload_length] {
                val = (val << 8) | (x as u64);
            }
            *buf = &buf[h.payload_length..];
            Ok(val)
        }
    }

    impl Encodable for &str {
        fn encode(&self, out: &mut dyn BufMut) {
            let bs = self.as_bytes();
            if bs.len() == 1 && bs[0] < 0x80 {
                out.put_u8(bs[0]);
            } else {
                Header { list: false, payload_length: bs.len() }.encode(out);
                out.put_slice(bs);
            }
        }
        fn length(&self) -> usize {
            let bs = self.as_bytes();
            if bs.len() == 1 && bs[0] < 0x80 {
                1
            } else {
                Header { list: false, payload_length: bs.len() }.length() + bs.len()
            }
        }
    }

    impl Encodable for String {
        fn encode(&self, out: &mut dyn BufMut) {
            let s: &str = self.as_str();
            s.encode(out);
        }
        fn length(&self) -> usize {
            let s: &str = self.as_str();
            s.length()
        }
    }

    impl Decodable for String {
        fn decode(buf: &mut &[u8]) -> Result<Self> {
            if buf.is_empty() {
                return Err(Error::InputTooShort);
            }
            if buf[0] < 0x80 {
                let b = buf[0];
                *buf = &buf[1..];
                return Ok(String::from_utf8(vec![b]).unwrap());
            }
            let h = Header::decode(buf)?;
            if h.list || buf.len() < h.payload_length {
                return Err(Error::InputTooShort);
            }
            let s = String::from_utf8(buf[..h.payload_length].to_vec()).unwrap();
            *buf = &buf[h.payload_length..];
            Ok(s)
        }
    }
}

use alloy_rlp::{Decodable, Encodable};

#[derive(Debug, PartialEq, Eq, alloy_rlp::RlpEncodable, alloy_rlp::RlpDecodable)]
struct TxHeader {
    nonce: u64,
    memo: String,
    #[rlp(skip)]
    cached_tag: u64,
}

#[derive(Debug, PartialEq, Eq, alloy_rlp::RlpEncodableWrapper, alloy_rlp::RlpDecodableWrapper)]
struct WrappedNonce(u64);

#[derive(Debug, PartialEq, Eq, alloy_rlp::RlpEncodable, alloy_rlp::RlpDecodable)]
#[rlp(trailing)]
struct TrailingTx {
    nonce: u64,
    opt_a: Option<u64>,
    opt_b: Option<u64>,
}

fn roundtrip<T: Encodable + Decodable + PartialEq + core::fmt::Debug>(val: &T) -> T {
    let mut buf = Vec::new();
    val.encode(&mut buf);
    assert_eq!(buf.len(), val.length());
    let mut slice: &[u8] = &buf;
    let dec = T::decode(&mut slice).expect("decode ok");
    assert!(slice.is_empty());
    dec
}

fn main() {
    let h = TxHeader { nonce: 42, memo: String::from("tempo"), cached_tag: 999 };
    let h2 = roundtrip(&h);
    assert_eq!(h2.nonce, 42);
    assert_eq!(h2.memo, "tempo");
    assert_eq!(h2.cached_tag, 0);

    let w = WrappedNonce(1024);
    let w2 = roundtrip(&w);
    assert_eq!(w2, w);

    let t1 = TrailingTx { nonce: 5, opt_a: None, opt_b: None };
    assert_eq!(roundtrip(&t1), t1);

    let t2 = TrailingTx { nonce: 5, opt_a: Some(9), opt_b: None };
    assert_eq!(roundtrip(&t2), t2);

    let t3 = TrailingTx { nonce: 5, opt_a: None, opt_b: Some(300) };
    assert_eq!(roundtrip(&t3), t3);

    println!("c52-derive-alloy-rlp-ok");
}
