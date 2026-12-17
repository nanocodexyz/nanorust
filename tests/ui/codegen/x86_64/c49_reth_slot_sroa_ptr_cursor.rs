// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2021 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2021 -C opt-level=2 %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

use std::cell::Cell;
use std::hint::black_box;
use std::marker::PhantomData;
use std::rc::Rc;

#[repr(C)]
struct Entry {
    tag: u32,
    span_a: u32,
    span_b: u32,
    span_c: u32,
    delim: u8,
    offset: isize,
}

#[derive(Copy, Clone)]
struct Cursor<'a> {
    ptr: *const Entry,
    scope: *const Entry,
    marker: PhantomData<&'a Entry>,
}

#[derive(Copy, Clone)]
struct StepCursor<'a> {
    cursor: Cursor<'a>,
    scope: u32,
}

#[derive(Copy, Clone)]
struct DelimSpan {
    join: u32,
    open: u32,
    close: u32,
}

struct ParseBuffer<'a> {
    cell: Cell<Cursor<'static>>,
    unexpected: Cell<Option<Rc<Cell<u64>>>>,
    scope: u32,
    marker: PhantomData<Cursor<'a>>,
}

struct ParseError {
    msg: String,
}

impl<'a> Cursor<'a> {
    #[inline(never)]
    fn group(self, wanted: u8) -> Option<(Cursor<'a>, DelimSpan, Cursor<'a>)> {
        let entry = unsafe { &*self.ptr };
        let scope_entry = unsafe { &*self.scope };
        assert_eq!(scope_entry.tag, 99);
        if entry.tag == 1 && entry.delim == wanted {
            let end = unsafe { self.ptr.offset(entry.offset) };
            let inner = Cursor {
                ptr: unsafe { self.ptr.add(1) },
                scope: end,
                marker: PhantomData,
            };
            let after = Cursor {
                ptr: end,
                scope: self.scope,
                marker: PhantomData,
            };
            let span = DelimSpan {
                join: entry.span_a,
                open: entry.span_b,
                close: entry.span_c,
            };
            Some((inner, span, after))
        } else {
            None
        }
    }
}

impl<'a> ParseBuffer<'a> {
    #[inline(never)]
    fn step<F, R>(&self, function: F) -> Result<R, ParseError>
    where
        F: for<'c> FnOnce(StepCursor<'c>) -> Result<(R, Cursor<'c>), ParseError>,
    {
        let step_cursor = StepCursor {
            cursor: self.cell.get(),
            scope: self.scope,
        };
        let (node, next) = function(step_cursor)?;
        self.cell.set(Cursor {
            ptr: next.ptr,
            scope: next.scope,
            marker: PhantomData,
        });
        Ok(node)
    }
}

#[inline(never)]
fn parse_delimited<'a>(
    input: &ParseBuffer<'a>,
    delimiter: u8,
) -> Result<(DelimSpan, ParseBuffer<'a>), ParseError> {
    input.step(|cursor| {
        let cur = cursor.cursor;
        if let Some((content, span, rest)) = cur.group(delimiter) {
            let unexpected = input.unexpected.take();
            let cloned = unexpected.clone();
            input.unexpected.set(unexpected);
            let nested = ParseBuffer {
                cell: Cell::new(Cursor {
                    ptr: content.ptr,
                    scope: content.scope,
                    marker: PhantomData,
                }),
                unexpected: Cell::new(cloned),
                scope: span.close,
                marker: PhantomData,
            };
            Ok(((span, nested), rest))
        } else {
            Err(ParseError {
                msg: format!("expected group at {}", cursor.scope),
            })
        }
    })
}

fn main() {
    let entries = [
        Entry {
            tag: 1,
            span_a: 10,
            span_b: 11,
            span_c: 12,
            delim: 1,
            offset: 2,
        },
        Entry {
            tag: 2,
            span_a: 20,
            span_b: 21,
            span_c: 22,
            delim: 0,
            offset: 0,
        },
        Entry {
            tag: 99,
            span_a: 30,
            span_b: 31,
            span_c: 32,
            delim: 0,
            offset: -2,
        },
        Entry {
            tag: 99,
            span_a: 40,
            span_b: 41,
            span_c: 42,
            delim: 0,
            offset: -3,
        },
    ];
    let base = entries.as_ptr();
    let end = unsafe { base.add(3) };
    let buf = ParseBuffer {
        cell: Cell::new(Cursor {
            ptr: base,
            scope: end,
            marker: PhantomData,
        }),
        unexpected: Cell::new(Some(Rc::new(Cell::new(7)))),
        scope: 1,
        marker: PhantomData,
    };
    let Ok((span, nested)) = parse_delimited(black_box(&buf), black_box(1)) else {
        panic!("expected ok");
    };
    assert_eq!(span.join, 10);
    assert_eq!(span.open, 11);
    assert_eq!(span.close, 12);
    assert_eq!(nested.scope, 12);
    let inner_cur = nested.cell.get();
    assert_eq!(inner_cur.ptr, unsafe { base.add(1) });
    assert_eq!(inner_cur.scope, unsafe { base.add(2) });
    let after_cur = buf.cell.get();
    assert_eq!(after_cur.ptr, unsafe { base.add(2) });
    assert_eq!(after_cur.scope, end);
    let after_scope = unsafe { &*after_cur.scope };
    assert_eq!(after_scope.tag, 99);
    let err = parse_delimited(black_box(&buf), black_box(2)).err().expect("err");
    assert_eq!(err.msg, "expected group at 1");
}
