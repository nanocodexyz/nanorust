use crate::x86::{assemble_text, sample_forms};

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed ^ 0x9e37_79b9_7f4a_7c15)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        assert!(bound > 0);
        self.next_u64() % bound
    }

    pub fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }
}

const NAMES64: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
];
const NAMES32: [&str; 16] = [
    "eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d",
];
const NAMES16: [&str; 16] = [
    "ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "r8w", "r9w", "r10w", "r11w", "r12w", "r13w", "r14w", "r15w",
];
const NAMES8: [&str; 16] = [
    "al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b",
];
const CONDITIONS: [&str; 16] = [
    "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
];
const ALU: [&str; 8] = ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"];
const SHIFTS: [&str; 7] = ["rol", "ror", "rcl", "rcr", "shl", "shr", "sar"];
const UNARY: [&str; 8] = ["not", "neg", "mul", "imul", "div", "idiv", "inc", "dec"];
const BMI3: [&str; 4] = ["mulx", "pdep", "pext", "andn"];
const BMIX: [&str; 5] = ["sarx", "shlx", "shrx", "bzhi", "bextr"];
const COUNTS: [&str; 5] = ["popcnt", "lzcnt", "tzcnt", "bsf", "bsr"];
const BITS: [&str; 4] = ["bt", "bts", "btr", "btc"];

fn gpr(rng: &mut Rng, bytes: u8) -> String {
    let number = rng.below(16) as usize;
    let number = if number == 4 && bytes != 8 { 0 } else { number };
    match bytes {
        8 => NAMES64[number],
        4 => NAMES32[number],
        2 => NAMES16[number],
        _ => NAMES8[number],
    }
    .to_string()
}

fn size(rng: &mut Rng) -> u8 {
    rng.pick(&[8, 8, 8, 4, 4, 2, 1])
}

fn ptr(bytes: u8) -> &'static str {
    match bytes {
        1 => "byte ptr ",
        2 => "word ptr ",
        4 => "dword ptr ",
        8 => "qword ptr ",
        16 => "xmmword ptr ",
        _ => "ymmword ptr ",
    }
}

fn mem(rng: &mut Rng, bytes: Option<u8>) -> String {
    let base = NAMES64[rng.below(16) as usize];
    let mut text = format!("[{base}");
    if rng.below(2) == 0 {
        let index = loop {
            let candidate = rng.below(16) as usize;
            if candidate != 4 {
                break NAMES64[candidate];
            }
        };
        let scale = rng.pick(&[1, 2, 4, 8]);
        text.push_str(&format!(" + {scale}*{index}"));
    }
    let disp: i64 = match rng.below(6) {
        0 => 0,
        1 => rng.below(128) as i64,
        2 => -(rng.below(129) as i64),
        3 => 128,
        4 => -129,
        _ => (rng.below(1 << 31) as i64) - (1 << 30),
    };
    if disp > 0 {
        text.push_str(&format!(" + {disp}"));
    } else if disp < 0 {
        text.push_str(&format!(" - {}", -disp));
    }
    text.push(']');
    match bytes {
        Some(bytes) => format!("{}{text}", ptr(bytes)),
        None => text,
    }
}

fn imm(rng: &mut Rng, bytes: u8) -> i64 {
    match (rng.below(4), bytes) {
        (0, _) => rng.below(256) as i64 - 128,
        (_, 1) => rng.below(256) as i64 - 128,
        (_, 2) => rng.below(1 << 16) as i64 - (1 << 15),
        _ => rng.below(1 << 32) as i64 - (1 << 31),
    }
}

fn vreg(rng: &mut Rng, wide: bool, low: bool) -> String {
    let number = rng.below(if low { 8 } else { 16 });
    format!("{}mm{number}", if wide { 'y' } else { 'x' })
}

fn integer_line(rng: &mut Rng) -> String {
    let bytes = size(rng);
    match rng.below(20) {
        0..=3 => {
            let op = rng.pick(&ALU);
            match rng.below(4) {
                0 => format!("{op} {}, {}", gpr(rng, bytes), gpr(rng, bytes)),
                1 => format!("{op} {}, {}", gpr(rng, bytes), mem(rng, None)),
                2 => format!("{op} {}, {}", mem(rng, None), gpr(rng, bytes)),
                _ => {
                    let value = imm(rng, bytes);
                    if rng.below(2) == 0 {
                        format!("{op} {}, {value}", gpr(rng, bytes))
                    } else {
                        format!("{op} {}, {value}", mem(rng, Some(bytes)))
                    }
                }
            }
        }
        4 | 5 => match rng.below(5) {
            0 => format!("mov {}, {}", gpr(rng, bytes), gpr(rng, bytes)),
            1 => format!("mov {}, {}", gpr(rng, bytes), mem(rng, None)),
            2 => format!("mov {}, {}", mem(rng, None), gpr(rng, bytes)),
            3 => format!("mov {}, {}", mem(rng, Some(bytes)), imm(rng, bytes)),
            _ => {
                let value = if bytes == 8 && rng.below(2) == 0 {
                    rng.next_u64() as i64
                } else {
                    imm(rng, bytes)
                };
                format!("mov {}, {value}", gpr(rng, bytes))
            }
        },
        6 => {
            let wide = rng.pick(&[8, 4]);
            format!("lea {}, {}", gpr(rng, wide), mem(rng, None))
        }
        7 => {
            let op = rng.pick(&SHIFTS);
            let target = if rng.below(2) == 0 {
                gpr(rng, bytes)
            } else {
                mem(rng, Some(bytes))
            };
            match rng.below(3) {
                0 => format!("{op} {target}, cl"),
                1 => format!("{op} {target}, 1"),
                _ => format!("{op} {target}, {}", rng.below(64)),
            }
        }
        8 => {
            let wide = rng.pick(&[8, 4, 2]);
            match rng.below(3) {
                0 => format!("imul {}, {}", gpr(rng, wide), gpr(rng, wide)),
                1 => format!("imul {}, {}", gpr(rng, wide), mem(rng, None)),
                _ => format!("imul {}, {}, {}", gpr(rng, wide), gpr(rng, wide), imm(rng, wide)),
            }
        }
        9 => {
            let wide = rng.pick(&[8, 4, 2]);
            let source = if rng.below(2) == 0 { gpr(rng, wide) } else { mem(rng, None) };
            format!("cmov{} {}, {source}", rng.pick(&CONDITIONS), gpr(rng, wide))
        }
        10 => {
            let target = if rng.below(2) == 0 { gpr(rng, 1) } else { mem(rng, Some(1)) };
            format!("set{} {target}", rng.pick(&CONDITIONS))
        }
        11 => {
            let wide = rng.pick(&[8, 4, 2]);
            let op = rng.pick(&BITS);
            if rng.below(2) == 0 {
                format!("{op} {}, {}", gpr(rng, wide), gpr(rng, wide))
            } else {
                format!("{op} {}, {}", mem(rng, Some(wide)), rng.below(256))
            }
        }
        12 => {
            let wide = rng.pick(&[8, 4, 2]);
            let op = rng.pick(&["shld", "shrd"]);
            let count = if rng.below(2) == 0 {
                "cl".to_string()
            } else {
                rng.below(64).to_string()
            };
            format!("{op} {}, {}, {count}", gpr(rng, wide), gpr(rng, wide))
        }
        13 => {
            let op = rng.pick(&["movzx", "movsx"]);
            let wide = rng.pick(&[8, 4, 2]);
            let from = if wide == 2 { 1 } else { rng.pick(&[1, 2]) };
            let source = if rng.below(2) == 0 { gpr(rng, from) } else { mem(rng, Some(from)) };
            format!("{op} {}, {source}", gpr(rng, wide))
        }
        14 => {
            let wide = rng.pick(&[8, 4]);
            let source = if rng.below(2) == 0 { gpr(rng, wide) } else { mem(rng, None) };
            match rng.below(3) {
                0 => format!("{} {}, {}, {source}", rng.pick(&BMI3), gpr(rng, wide), gpr(rng, wide)),
                1 => format!("{} {}, {source}, {}", rng.pick(&BMIX), gpr(rng, wide), gpr(rng, wide)),
                _ => format!("rorx {}, {source}, {}", gpr(rng, wide), rng.below(64)),
            }
        }
        15 => {
            let wide = rng.pick(&[8, 4]);
            let source = if rng.below(2) == 0 { gpr(rng, wide) } else { mem(rng, None) };
            format!("{} {}, {source}", rng.pick(&["adcx", "adox"]), gpr(rng, wide))
        }
        16 => {
            let wide = rng.pick(&[8, 4, 2]);
            let source = if rng.below(2) == 0 { gpr(rng, wide) } else { mem(rng, None) };
            format!("{} {}, {source}", rng.pick(&COUNTS), gpr(rng, wide))
        }
        17 => {
            let target = if rng.below(2) == 0 {
                gpr(rng, bytes)
            } else {
                mem(rng, Some(bytes))
            };
            format!("{} {target}", rng.pick(&UNARY))
        }
        18 => {
            let value = imm(rng, bytes);
            if rng.below(2) == 0 {
                format!("test {}, {}", gpr(rng, bytes), gpr(rng, bytes))
            } else {
                format!("test {}, {value}", gpr(rng, bytes))
            }
        }
        _ => {
            let wide = rng.pick(&[8, 4]);
            format!("bswap {}", gpr(rng, wide))
        }
    }
}

fn vector_line(rng: &mut Rng, forms: &[(&'static str, char, char, char)]) -> Option<String> {
    let (name, form, vex_kind, width) = rng.pick(forms);
    let use_vex = match vex_kind {
        'n' => false,
        'o' | 'p' => true,
        _ => width == 'y' || rng.below(2) == 0,
    };
    let wide = use_vex && (width == 'y' || (width == 'b' && rng.below(2) == 0));
    let mnemonic = if use_vex && !matches!(vex_kind, 'o' | 'p') {
        format!("v{name}")
    } else {
        name.to_string()
    };
    let three = use_vex && matches!(vex_kind, 'd' | 'o');
    let dst = vreg(rng, wide, false);
    let head = if three {
        format!("{mnemonic} {dst}, {}, ", vreg(rng, wide, false))
    } else {
        format!("{mnemonic} {dst}, ")
    };
    let source = if rng.below(3) == 0 {
        mem(rng, None)
    } else {
        vreg(rng, wide, use_vex)
    };
    let line = match form {
        'r' => format!("{head}{source}"),
        'i' => format!("{head}{source}, {}", rng.below(256)),
        's' if use_vex => format!("{mnemonic} {dst}, {}, {}", vreg(rng, wide, true), rng.below(256)),
        's' => format!("{mnemonic} {dst}, {}", rng.below(256)),
        'm' => format!("{mnemonic} {}, {}", mem(rng, None), vreg(rng, wide, false)),
        _ => return None,
    };
    Some(line)
}

pub fn sample_lines(seed: u64, count: u32) -> Vec<String> {
    let mut rng = Rng::new(seed);
    let forms = sample_forms();
    let mut lines = Vec::with_capacity(count as usize);
    while lines.len() < count as usize {
        let line = if rng.below(3) == 0 {
            match vector_line(&mut rng, &forms) {
                Some(line) => line,
                None => continue,
            }
        } else {
            integer_line(&mut rng)
        };
        if assemble_text(&line, false).is_ok() {
            lines.push(line);
        }
    }
    lines
}

pub fn encode_lines(lines: &[String]) -> Result<Vec<Vec<u8>>, String> {
    lines
        .iter()
        .map(|line| assemble_text(line, false).map_err(|error| format!("'{line}': {error}")))
        .collect()
}
