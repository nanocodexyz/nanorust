// RUN: %rustc --crate-type bin -C opt-level=2 %backend -o "%t" "%s"
// RUN: "%t" | %FileCheck "%s"

// CHECK: example.com: Ok(())
// CHECK-NEXT: a.b: Ok(())
// CHECK-NEXT: localhost: Ok(())

enum S {
    Start,
    Letter,
    Num,
    Hyphen,
}

#[inline(never)]
fn validate(input: &[u8]) -> Result<(), ()> {
    if input.is_empty() || input.len() > 253 {
        return Err(());
    }
    let (mut start, mut state, mut idx) = (0, S::Start, 0);
    loop {
        let ch = if idx < input.len() {
            Some(input[idx])
        } else {
            None
        };
        match ch {
            Some(b'a'..=b'z' | b'A'..=b'Z' | b'_') => state = S::Letter,
            Some(b'0'..=b'9') => {
                state = match state {
                    S::Start | S::Num => S::Num,
                    _ => S::Letter,
                }
            }
            Some(b'.') | None => {
                let len = idx - start;
                if len == 0 || len > 63 || matches!(state, S::Hyphen) {
                    return Err(());
                }
                if idx + 1 >= input.len() {
                    break;
                }
                idx += 1;
                start = idx;
                state = S::Start;
                continue;
            }
            Some(b'-') => {
                if idx == start {
                    return Err(());
                } else {
                    state = S::Hyphen;
                }
            }
            _ => return Err(()),
        }
        idx += 1;
    }
    if matches!(state, S::Num) {
        Err(())
    } else {
        Ok(())
    }
}

fn main() {
    for h in ["example.com", "a.b", "localhost"] {
        println!("{h}: {:?}", validate(h.as_bytes()));
    }
}
