// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

pub struct Parser<'a> {
    src: &'a [u8],
    offset: usize,
}

impl<'a> Parser<'a> {
    #[inline(always)]
    fn scan_string(&mut self) -> usize {
        self.offset += 1;
        let start = self.offset;
        while self.offset < self.src.len() {
            let b = self.src[self.offset];
            if b == b'"' || b == b'\\' || b < 0x20 {
                break;
            }
            self.offset += 1;
        }
        self.offset - start
    }

    #[inline(always)]
    fn skip_ws(&mut self) {
        while self.offset < self.src.len() {
            match self.src[self.offset] {
                b' ' | b'\t' | b'\n' | b'\r' => self.offset += 1,
                _ => break,
            }
        }
    }
}

// CHECK-LABEL: <is_ascii_export>:
// CHECK: pmovmskb
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn is_ascii_export(ptr: *const u8, len: usize) -> bool {
    let s = unsafe { core::slice::from_raw_parts(ptr, len) };
    let mut i = 0;
    while i < s.len() {
        if s[i] >= 0x80 {
            return false;
        }
        i += 1;
    }
    true
}

// CHECK-LABEL: <scan_string_export>:
// CHECK: pmovmskb
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn scan_string_export(p: &mut Parser<'_>) -> usize {
    p.scan_string()
}

// CHECK-LABEL: <skip_ws_export>:
// CHECK: pmovmskb
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn skip_ws_export(p: &mut Parser<'_>) {
    p.skip_ws()
}

fn main() {
    for &n in &[0usize, 1, 7, 15, 16, 17, 31, 32, 33, 64, 129] {
        for &stop_byte in &[b'"', b'\\', 0x00, 0x1f] {
            let mut buf = vec![b'"'];
            buf.extend((0..n).map(|i| b'a' + (i % 26) as u8));
            buf.push(stop_byte);
            buf.push(b'z');
            let mut p = Parser { src: &buf, offset: 0 };
            let scanned = scan_string_export(&mut p);
            assert_eq!(scanned, n);
            assert_eq!(p.offset, n + 1);
        }

        let mut no_term = vec![b'"'];
        no_term.extend((0..n).map(|i| b'a' + (i % 26) as u8));
        let mut p = Parser { src: &no_term, offset: 0 };
        let scanned = scan_string_export(&mut p);
        assert_eq!(scanned, n);
        assert_eq!(p.offset, n + 1);

        let ws_chars = [b' ', b'\t', b'\n', b'\r'];
        let mut ws: Vec<u8> = (0..n).map(|i| ws_chars[i % 4]).collect();
        ws.push(b'x');
        let mut p = Parser { src: &ws, offset: 0 };
        skip_ws_export(&mut p);
        assert_eq!(p.offset, n);

        let ws_only: Vec<u8> = (0..n).map(|i| ws_chars[i % 4]).collect();
        let mut p = Parser { src: &ws_only, offset: 0 };
        skip_ws_export(&mut p);
        assert_eq!(p.offset, n);

        let mut ascii = vec![b'a'; n];
        assert!(is_ascii_export(ascii.as_ptr(), ascii.len()));
        if n > 0 {
            for &pos in &[0usize, n / 2, n - 1] {
                ascii[pos] = 0x80;
                assert!(!is_ascii_export(ascii.as_ptr(), ascii.len()));
                ascii[pos] = b'a';
            }
        }
    }
}
