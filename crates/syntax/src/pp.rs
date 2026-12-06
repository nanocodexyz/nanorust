use nanorust_sim_core::{Canary, armed};
use std::collections::VecDeque;

pub const MARGIN: isize = 78;
pub const MIN_SPACE: isize = 60;
pub const INDENT_UNIT: isize = 4;
const SIZE_INFINITY: isize = 0xffff;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Breaks {
    Consistent,
    Inconsistent,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum Token {
    String(String),
    Break { offset: isize, blank: isize, comma: bool },
    Begin { offset: isize, breaks: Breaks },
    End,
}

#[derive(Clone, Copy)]
enum Frame {
    Fits,
    Broken { indent: usize, breaks: Breaks },
}

struct Entry {
    token: Token,
    size: isize,
}

pub struct Pp {
    out: String,
    space: isize,
    buf: VecDeque<Entry>,
    buf_offset: usize,
    left_total: isize,
    right_total: isize,
    scan_stack: VecDeque<usize>,
    print_stack: Vec<Frame>,
    indent: usize,
    pending_indentation: isize,
    open_boxes: usize,
}

impl Default for Pp {
    fn default() -> Self {
        Self::new()
    }
}

impl Pp {
    pub fn new() -> Pp {
        Pp {
            out: String::new(),
            space: if armed(Canary::SyntaxAssertMessageUnbroken) {
                SIZE_INFINITY * 64
            } else {
                MARGIN
            },
            buf: VecDeque::new(),
            buf_offset: 0,
            left_total: 0,
            right_total: 0,
            scan_stack: VecDeque::new(),
            print_stack: Vec::new(),
            indent: 0,
            pending_indentation: 0,
            open_boxes: 0,
        }
    }

    fn push(&mut self, token: Token, size: isize) -> usize {
        let index = self.buf_offset + self.buf.len();
        self.buf.push_back(Entry { token, size });
        index
    }

    fn entry(&mut self, index: usize) -> &mut Entry {
        &mut self.buf[index - self.buf_offset]
    }

    fn reset_totals(&mut self) {
        self.left_total = 1;
        self.right_total = 1;
        self.buf.clear();
    }

    fn scan_begin(&mut self, offset: isize, breaks: Breaks) {
        if self.scan_stack.is_empty() {
            self.reset_totals();
        }
        let right = self.push(Token::Begin { offset, breaks }, -self.right_total);
        self.scan_stack.push_back(right);
        self.open_boxes += 1;
    }

    pub fn end(&mut self) {
        assert!(self.open_boxes > 0);
        self.open_boxes -= 1;
        if self.scan_stack.is_empty() {
            self.print_end();
        } else {
            let right = self.push(Token::End, -1);
            self.scan_stack.push_back(right);
        }
    }

    fn scan_break(&mut self, offset: isize, blank: isize, comma: bool) {
        if self.scan_stack.is_empty() {
            self.reset_totals();
        } else {
            self.check_stack(0);
        }
        let right = self.push(Token::Break { offset, blank, comma }, -self.right_total);
        self.scan_stack.push_back(right);
        self.right_total += blank;
    }

    pub fn word(&mut self, text: &str) {
        if self.scan_stack.is_empty() {
            self.print_string(text);
        } else {
            let len = text.len() as isize;
            self.push(Token::String(text.to_string()), len);
            self.right_total += len;
            self.check_stream();
        }
    }

    pub fn offset(&mut self, offset: isize) {
        if let Some(Entry {
            token: Token::Break { offset: existing, .. },
            ..
        }) = self.buf.back_mut()
        {
            *existing += offset;
        }
    }

    fn check_stream(&mut self) {
        while self.right_total - self.left_total > self.space {
            if self.scan_stack.front() == Some(&self.buf_offset) {
                self.scan_stack.pop_front();
                self.buf.front_mut().expect("buffered").size = SIZE_INFINITY;
            }
            self.advance_left();
            if self.buf.is_empty() {
                break;
            }
        }
    }

    fn advance_left(&mut self) {
        while self.buf.front().is_some_and(|entry| entry.size >= 0) {
            let left = self.buf.pop_front().expect("buffered");
            self.buf_offset += 1;
            match left.token {
                Token::String(text) => {
                    self.left_total += text.len() as isize;
                    self.print_string(&text);
                }
                Token::Break { offset, blank, comma } => {
                    self.left_total += blank;
                    self.print_break(offset, blank, comma, left.size);
                }
                Token::Begin { offset, breaks } => self.print_begin(offset, breaks, left.size),
                Token::End => self.print_end(),
            }
        }
    }

    fn check_stack(&mut self, mut depth: usize) {
        while let Some(&index) = self.scan_stack.back() {
            let right_total = self.right_total;
            let entry = self.entry(index);
            match entry.token {
                Token::Begin { .. } => {
                    if depth == 0 {
                        break;
                    }
                    entry.size += right_total;
                    self.scan_stack.pop_back();
                    depth -= 1;
                }
                Token::End => {
                    entry.size = 1;
                    self.scan_stack.pop_back();
                    depth += 1;
                }
                _ => {
                    entry.size += right_total;
                    self.scan_stack.pop_back();
                    if depth == 0 {
                        break;
                    }
                }
            }
        }
    }

    fn print_begin(&mut self, offset: isize, breaks: Breaks, size: isize) {
        if size > self.space {
            self.print_stack.push(Frame::Broken {
                indent: self.indent,
                breaks,
            });
            self.indent = (self.indent as isize + offset) as usize;
        } else {
            self.print_stack.push(Frame::Fits);
        }
    }

    fn print_end(&mut self) {
        if let Some(Frame::Broken { indent, .. }) = self.print_stack.pop() {
            self.indent = indent;
        }
    }

    fn print_break(&mut self, offset: isize, blank: isize, comma: bool, size: isize) {
        let top = self.print_stack.last().copied().unwrap_or(Frame::Broken {
            indent: 0,
            breaks: Breaks::Inconsistent,
        });
        let fits = match top {
            Frame::Fits => true,
            Frame::Broken {
                breaks: Breaks::Consistent,
                ..
            } => false,
            Frame::Broken {
                breaks: Breaks::Inconsistent,
                ..
            } => size <= self.space,
        };
        if fits {
            self.pending_indentation += blank;
            self.space -= blank;
        } else {
            if comma {
                self.out.push(',');
            }
            self.out.push('\n');
            let indent = self.indent as isize + offset;
            self.pending_indentation = indent;
            self.space = (MARGIN - indent).max(MIN_SPACE);
        }
    }

    fn print_string(&mut self, text: &str) {
        for _ in 0..self.pending_indentation {
            self.out.push(' ');
        }
        self.pending_indentation = 0;
        self.out.push_str(text);
        self.space -= text.len() as isize;
    }

    pub fn ibox(&mut self, indent: isize) {
        self.scan_begin(indent, Breaks::Inconsistent);
    }

    pub fn cbox(&mut self, indent: isize) {
        self.scan_begin(indent, Breaks::Consistent);
    }

    pub fn rbox(&mut self, indent: isize, breaks: Breaks) {
        self.scan_begin(indent, breaks);
    }

    pub fn break_offset(&mut self, blank: usize, offset: isize) {
        self.scan_break(offset, blank as isize, false);
    }

    pub fn trailing_comma_or_space(&mut self) {
        self.scan_break(0, 1, true);
    }

    pub fn space(&mut self) {
        self.break_offset(1, 0);
    }

    pub fn zerobreak(&mut self) {
        self.break_offset(0, 0);
    }

    pub fn nbsp(&mut self) {
        self.word(" ");
    }

    pub fn word_space(&mut self, text: &str) {
        self.word(text);
        self.space();
    }

    pub fn word_nbsp(&mut self, text: &str) {
        self.word(text);
        self.nbsp();
    }

    pub fn eof(mut self) -> String {
        assert_eq!(self.open_boxes, 0);
        if !self.scan_stack.is_empty() {
            self.check_stack(0);
            self.advance_left();
        }
        self.out
    }
}
