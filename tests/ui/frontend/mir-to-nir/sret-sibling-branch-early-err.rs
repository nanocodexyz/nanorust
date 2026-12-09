// RUN: %rustc %backend --edition=2024 -Copt-level=0 "%s" -o "%t.o0" && "%t.o0" | %FileCheck "%s"
// RUN: %rustc %backend --edition=2024 -Copt-level=1 "%s" -o "%t.o1" && "%t.o1" | %FileCheck "%s"
// RUN: %rustc %backend --edition=2024 -Copt-level=2 "%s" -o "%t.o2" && "%t.o2" | %FileCheck "%s"
// RUN: %rustc %backend --edition=2024 -Copt-level=3 "%s" -o "%t.o3" && "%t.o3" | %FileCheck "%s"
// CHECK: err = "metadata limit exceeded"
// CHECK-NEXT: ok = true
// CHECK-NEXT: untagged = legacy
// CHECK-NEXT: done

use std::hint::black_box;

#[allow(dead_code)]
#[derive(Clone, Debug)]
struct Source {
    input: Vec<u8>,
    version: String,
    endpoint: String,
}

const LIMIT: usize = 100;

#[inline(never)]
fn measure(v: &[u8]) -> Result<Vec<u8>, ()> {
    Ok(black_box(v.to_vec()))
}

#[inline(never)]
fn cache(
    retained: usize,
    key: String,
    result: Result<Option<Source>, String>,
) -> Result<Option<Source>, String> {
    let result = result.map_err(|e| e.chars().take(10).collect::<String>());
    let source_bytes = match &result {
        Ok(Some(s)) => measure(&s.input).map_err(|_| "failed to measure".to_string())?.len(),
        Ok(None) | Err(_) => 0,
    };
    let extra = key.len();
    black_box(source_bytes);
    if retained.saturating_add(extra) > LIMIT {
        return Err("metadata limit exceeded".to_string());
    }
    black_box(&key);
    result
}

#[derive(Debug, PartialEq)]
struct LegacyTx {
    nonce: u64,
    gas_price: u128,
    input: Vec<u8>,
}

#[derive(Debug, PartialEq)]
struct Eip1559Tx {
    nonce: u64,
    max_fee: u128,
    input: Vec<u8>,
    access_list: Vec<u64>,
}

#[derive(Debug, PartialEq)]
enum TxEnvelope {
    Legacy(LegacyTx),
    Eip1559(Eip1559Tx),
}

#[inline(never)]
fn try_eip1559(tag: Option<u8>, input: &[u8]) -> Result<Eip1559Tx, String> {
    if tag == Some(2) {
        Ok(Eip1559Tx {
            nonce: 1,
            max_fee: 2,
            input: input.to_vec(),
            access_list: vec![10, 20],
        })
    } else {
        Err("missing type".to_string())
    }
}

#[inline(never)]
fn try_legacy(input: &[u8]) -> Result<LegacyTx, String> {
    Ok(LegacyTx {
        nonce: 7,
        gas_price: 99,
        input: input.to_vec(),
    })
}

#[inline(never)]
fn decode_untagged(tag: Option<u8>, raw: Vec<u8>) -> Result<TxEnvelope, String> {
    let first = try_eip1559(tag, &raw);
    if let Ok(tx) = first {
        return Ok(TxEnvelope::Eip1559(tx));
    }
    let fallback = try_legacy(&raw)?;
    Ok(TxEnvelope::Legacy(fallback))
}

fn main() {
    let s = Source {
        input: b"{\"language\":\"Solidity\"}".to_vec(),
        version: "0.8.30".into(),
        endpoint: "https://sourcify.dev/server".into(),
    };
    let r = cache(black_box(LIMIT), "https://sourcify.dev/server".into(), Ok(Some(s.clone())));
    match &r {
        Err(e) => println!("err = {e:?}"),
        Ok(o) => println!("ok = {}", o.is_some()),
    }
    assert_eq!(r.as_ref().err().map(String::as_str), Some("metadata limit exceeded"));
    drop(r);

    let r2 = cache(black_box(0), "short".into(), Ok(Some(s)));
    match &r2 {
        Err(e) => println!("err = {e:?}"),
        Ok(o) => println!("ok = {}", o.is_some()),
    }
    assert!(r2.is_ok());
    drop(r2);

    let tx = decode_untagged(black_box(None), black_box(vec![0xaa, 0xbb, 0xcc])).unwrap();
    match tx {
        TxEnvelope::Legacy(l) => {
            assert_eq!(l.input, vec![0xaa, 0xbb, 0xcc]);
            println!("untagged = legacy");
        }
        TxEnvelope::Eip1559(_) => panic!("unexpected variant"),
    }
    println!("done");
}
