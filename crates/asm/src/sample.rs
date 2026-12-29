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
    let seg = match rng.below(6) {
        0 => "fs:",
        1 => "gs:",
        _ => "",
    };
    let disp: i64 = match rng.below(6) {
        0 => 0,
        1 => rng.below(128) as i64,
        2 => -(rng.below(129) as i64),
        3 => 128,
        4 => -129,
        _ => (rng.below(1 << 31) as i64) - (1 << 30),
    };
    let text = if !seg.is_empty() && rng.below(3) == 0 {
        if rng.below(2) == 0 {
            format!("{seg}{disp}")
        } else {
            format!("{seg}[{disp}]")
        }
    } else {
        let base = NAMES64[rng.below(16) as usize];
        let mut text = format!("{seg}[{base}");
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
        if disp > 0 {
            text.push_str(&format!(" + {disp}"));
        } else if disp < 0 {
            text.push_str(&format!(" - {}", -disp));
        }
        text.push(']');
        text
    };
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
        let line = if rng.below(8) == 0 {
            gpr_vector_line(&mut rng)
        } else if rng.below(3) == 0 {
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

const A64_TEMPLATES: &[&str] = &[
    "add X, X, X",
    "add X, X, X, lsl #S6",
    "adds W, W, W, lsr #S5",
    "add XS, XS, #I12",
    "sub XS, XS, #I12, lsl #12",
    "subs X, X, #I12",
    "cmp X, #I12",
    "cmn W, #I12",
    "cmp X, X, asr #S6",
    "neg X, X",
    "negs W, W",
    "adc X, X, X",
    "adcs W, W, W",
    "sbc X, X, X",
    "sbcs X, X, X",
    "ngc X, X",
    "ngcs W, W",
    "and X, X, X",
    "orr W, W, W, ror #S5",
    "eor X, X, X, lsl #S6",
    "ands X, X, X",
    "bic X, X, X",
    "orn W, W, W",
    "eon X, X, X",
    "bics X, X, X",
    "and X, X, #BM",
    "orr W, W, #BMW",
    "eor X, X, #BM",
    "tst X, X",
    "tst X, #BM",
    "mvn X, X",
    "mov X, X",
    "mov XS, XS",
    "mov X, #MOV",
    "mov W, #MOVW",
    "movk X, #I16, lsl #H64",
    "movz W, #I16, lsl #H32",
    "movn X, #I16",
    "mul X, X, X",
    "madd X, X, X, X",
    "msub W, W, W, W",
    "mneg X, X, X",
    "umulh X, X, X",
    "smulh X, X, X",
    "umull X, W, W",
    "smaddl X, W, W, X",
    "udiv X, X, X",
    "sdiv W, W, W",
    "lsl X, X, #S6",
    "lsr W, W, #S5",
    "asr X, X, #S6",
    "ror X, X, #S6",
    "lsl X, X, X",
    "asr W, W, W",
    "extr X, X, X, #S6",
    "sbfx X, X, #FIELD",
    "ubfx W, W, #FIELDW",
    "csel X, X, X, CC",
    "csinc W, W, W, CC",
    "csinv X, X, X, CC",
    "csneg X, X, X, CC",
    "cset X, CS",
    "csetm W, CS",
    "cinc X, X, CS",
    "cinv X, X, CS",
    "cneg W, W, CS",
    "ccmp X, X, #NZCV, CC",
    "ccmn W, #I5, #NZCV, CC",
    "clz X, X",
    "rbit W, W",
    "rev X, X",
    "rev16 W, W",
    "ldr X, [B, #O8]",
    "ldr W, [B, #O4]",
    "str X, [B, #O8]",
    "ldur X, [B, #SIMM9]",
    "stur W, [B, #SIMM9]",
    "ldr X, [B, #SIMM9]",
    "ldr T, [B, #SIMM9]!",
    "str T, [B], #SIMM9",
    "ldrb TW, [B, #O1]",
    "strb TW, [B], #SIMM9",
    "ldrh W, [B, #O2]",
    "ldrsw X, [B, #O4]",
    "ldr X, [B, X, lsl #3]",
    "ldr Q, [B, #O16]",
    "str D, [B, #O8]",
    "ldr S, [B, #O4]",
    "ldur Q, [B, #SIMM9]",
    "ldp X, X, [B, #P8]",
    "stp T, T, [B, #P8]!",
    "ldp T, T, [B], #P8",
    "stp W, W, [B, #P4]",
    "ldp Q, Q, [B, #P16]",
    "stp D, D, [B, #P8]!",
    "prfm pldl1keep, [B, #O8]",
    "fmov X, D",
    "fmov D, X",
    "fmov W, S",
    "fmov S, W",
    "fmov X, VE1D",
    "fmov VE1D, X",
    "fmadd D, D, D, D",
    "fnmsub S, S, S, S",
    "fmsub D, D, D, D",
    "fnmadd S, S, S, S",
    "fadd D, D, D",
    "fdiv S, S, S",
    "fmaxnm D, D, D",
    "fnmul S, S, S",
    "fmin D, D, D",
    "fsqrt D, D",
    "fabs S, S",
    "frintm D, D",
    "frintx S, S",
    "fadd H, H, H",
    "fsub H, H, H",
    "fmul H, H, H",
    "fdiv H, H, H",
    "fsqrt H, H",
    "fmadd H, H, H, H",
    "add V, V, V",
    "sub V, V, V",
    "mul VBHS, VBHS, VBHS",
    "and V16B, V16B, V16B",
    "orr V8B, V8B, V8B",
    "eor V16B, V16B, V16B",
    "bic V16B, V16B, V16B",
    "bit V16B, V16B, V16B",
    "bsl V8B, V8B, V8B",
    "cmhi V, V, V",
    "cmeq V, V, V",
    "sqrdmulh VHS, VHS, VHS",
    "sqdmulh VHS, VHS, VHS",
    "umax VBHS, VBHS, VBHS",
    "urhadd VBHS, VBHS, VBHS",
    "addp V, V, V",
    "umull V2D, V2S, V2S",
    "umull2 V2D, V4S, V4S",
    "smlal V4S, V4H, V4H",
    "smlal2 V4S, V8H, V8H",
    "umlal V8H, V8B, V8B",
    "smull V2D, V2S, V2S",
    "pmull V8H, V8B, V8B",
    "mls V8H, V8H, VLOWH",
    "mul V4S, V4S, VELS",
    "sqrdmulh V8H, V8H, VLOWH",
    "sqdmulh V4S, V4S, VELS",
    "umull V2D, V2S, VELS",
    "rev64 V4S, V4S",
    "rev64 V16B, V16B",
    "cnt V16B, V16B",
    "not V8B, V8B",
    "neg V, V",
    "abs V, V",
    "uaddlp V2D, V4S",
    "saddlp V8H, V16B",
    "xtn V2S, V2D",
    "xtn V8B, V8H",
    "xtn2 V8H, V4S",
    "sqxtun V8B, V8H",
    "uqxtn V4H, V4S",
    "uaddlv H, V16B",
    "uaddlv S, V8H",
    "addv S, V4S",
    "umaxv B, V16B",
    "shl V2D, V2D, #S6",
    "shl V4S, V4S, #S5",
    "sli V8B, V8B, #S3",
    "ushr V2D, V2D, #R64",
    "sshr V8H, V8H, #R16",
    "usra V2D, V2D, #R64",
    "srshr V8H, V8H, #R16",
    "sri V4S, V4S, #R32",
    "shrn V2S, V2D, #R32",
    "shrn V8B, V8H, #R8",
    "ushll V2D, V2S, #S5",
    "zip1 V, V, V",
    "zip2 V4S, V4S, V4S",
    "uzp1 V8H, V8H, V8H",
    "uzp2 V, V, V",
    "trn1 V2D, V2D, V2D",
    "trn2 V16B, V16B, V16B",
    "ext V16B, V16B, V16B, #I4",
    "tbl V16B, L1:16b, V16B",
    "tbl V8B, L2:16b, V8B",
    "dup V2D, X",
    "dup V8H, W",
    "dup V4S, VELS",
    "mov VE1D, X",
    "mov VELH, W",
    "mov X, VE1D",
    "umov W, VELS",
    "mov V16B, V16B",
    "movi V2D, #BYTES",
    "movi V16B, #I8",
    "movi V4S, #I8, lsl #L32",
    "movi V8H, #I8, lsl #L16",
    "mvni V4S, #I8",
    "bic V8H, #I8, lsl #L16",
    "orr V4S, #I8, lsl #L32",
    "eor3 V16B, V16B, V16B, V16B",
    "bcax V16B, V16B, V16B, V16B",
    "rax1 V2D, V2D, V2D",
    "xar V2D, V2D, V2D, #S6",
    "ld1 L1:16b, [B]",
    "ld1 L2:8h, [B], #32",
    "ld1.1d { v0- v3}, [B], #32",
    "st1.1d { v4 - v7 }, [B], #32",
    "ld1r.2d { v26 }, [B], #8",
    "eor3.16b v25, v20, v15, v10",
    "rax1.2d v30, v25, v27",
    "xar.2d v25, v1, v30, #64 - 1",
    "bcax.16b v0, v25, v27, v26",
    "st1 L3:4s, [B], #48",
    "ld3 L3:16b, [B], #48",
    "st3 L3:8b, [B], #24",
    "ld1r L1:2d, [B], #8",
    "ld1r L1:4s, [B]",
    "fcvt S, H",
    "fcvt H, S",
    "fcvt D, H",
    "fcvt H, D",
    "fcvt S, D",
    "fcvt D, S",
    "fcmp S, S",
    "fcmp D, D",
    "fcmp S, #0.0",
    "fcmp D, #0.0",
    "fcmpe D, D",
    "fcsel D, D, D, CC",
    "scvtf D, X",
    "ucvtf S, W",
    "fcvtzs X, D",
    "fcvtzu W, S",
    "fcvtns X, D",
    "fcvtms W, S",
    "fcvtps X, D",
    "fcvtas W, S",
    "fcvtl V4S, V4H",
    "fcvtl2 V4S, V8H",
    "fcvtl V2D, V2S",
    "fcvtl2 V2D, V4S",
    "fcvtn V4H, V4S",
    "fcvtn2 V8H, V4S",
    "fcvtn V2S, V2D",
    "fcvtn2 V4S, V2D",
    "rbit V16B, V16B",
    "rbit V8B, V8B",
    "pmul V16B, V16B, V16B",
    "pmull V1Q, V1D, V1D",
    "pmull2 V1Q, V2D, V2D",
    "pmull2 V8H, V16B, V16B",
    "aese V16B, V16B",
    "aesd V16B, V16B",
    "aesmc V16B, V16B",
    "aesimc V16B, V16B",
    "sha1c Q, S, V4S",
    "sha1p Q, S, V4S",
    "sha1m Q, S, V4S",
    "sha1h S, S",
    "sha1su0 V4S, V4S, V4S",
    "sha1su1 V4S, V4S",
    "sha256h Q, Q, V4S",
    "sha256h2 Q, Q, V4S",
    "sha256su0 V4S, V4S",
    "sha256su1 V4S, V4S, V4S",
    "sha512h Q, Q, V2D",
    "sha512h2 Q, Q, V2D",
    "sha512su0 V2D, V2D",
    "sha512su1 V2D, V2D, V2D",
    "wfe",
    "wfi",
    "sev",
    "sevl",
    "csdb",
    "clrex",
    "clrex #I4",
    "isb",
    "isb sy",
    "dsb nsh",
    "dsb osh",
    "dsb ish",
    "dmb osh",
    "dmb ish",
    "dmb sy",
    "mrs X, tpidr_el0",
    "mrs X, tpidrro_el0",
    "mrs X, cntvct_el0",
    "mrs X, cntpct_el0",
    "mrs X, ctr_el0",
    "mrs X, pmccntr_el0",
    "mrs X, s3_3_c13_c0_2",
    "dc zva, X",
    "ic ivau, X",
    "rev64 X, X",
    "ldar X, [B]",
    "ldarb W, [B]",
    "stlr X, [B]",
    "stlrh W, [B]",
    "ldaxr X, [B]",
    "ldxr W, [B]",
    "stlxr TW, X, [B]",
    "stxrb TW, W, [B]",
    "ldxp T, T, [B]",
    "ldaxp TW, TW, [B]",
    "stxp TW, X, X, [B]",
    "stlxp TW, W, W, [B]",
];

pub fn sample_a64_lines(seed: u64, count: u32) -> Vec<String> {
    let mut rng = Rng::new(seed ^ 0xa64);
    let mut lines = Vec::with_capacity(count as usize);
    while lines.len() < count as usize {
        let template = rng.pick(A64_TEMPLATES);
        let line = fill_a64(&mut rng, template);
        if crate::aarch64::assemble(&line, &[]).is_ok() {
            lines.push(line);
        }
    }
    lines
}

fn bitmask_value(rng: &mut Rng, width: u64) -> u64 {
    let sizes: &[u64] = if width == 64 { &[2, 4, 8, 16, 32, 64] } else { &[2, 4, 8, 16, 32] };
    let size = sizes[rng.below(sizes.len() as u64) as usize];
    let ones = 1 + rng.below(size - 1);
    let mask = if size == 64 { u64::MAX } else { (1u64 << size) - 1 };
    let run = (1u64 << ones) - 1;
    let rotation = rng.below(size);
    let element = if rotation == 0 {
        run
    } else {
        ((run >> rotation) | (run << (size - rotation))) & mask
    };
    let mut value = 0u64;
    let mut shift = 0;
    while shift < width {
        value |= element << shift;
        shift += size;
    }
    value
}

fn fill_a64(rng: &mut Rng, template: &str) -> String {
    let arrangements = ["8b", "16b", "4h", "8h", "2s", "4s", "2d"];
    let bhs = ["8b", "16b", "4h", "8h", "2s", "4s"];
    let hs = ["4h", "8h", "2s", "4s"];
    let conds = [
        "eq", "ne", "cs", "hs", "cc", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le",
    ];
    let base = rng.below(9);
    let base_name = if base == 8 { "sp".to_string() } else { format!("x{base}") };
    let mut vector_arr: Option<&str> = None;
    let mut out = String::new();
    for token in template.split_inclusive([' ', ',', ']']) {
        let trimmed = token.trim_end_matches([' ', ',', ']', '!']);
        let tail = &token[trimmed.len()..];
        let (prefix, key) = match trimmed.strip_prefix('#') {
            Some(key) => ("#", key),
            None => match trimmed.strip_prefix('[') {
                Some(key) => ("[", key),
                None => ("", trimmed),
            },
        };
        let gpr = |rng: &mut Rng, wide: bool| match (rng.below(32), wide) {
            (31, true) => "xzr".to_string(),
            (31, false) => "wzr".to_string(),
            (n, true) => format!("x{n}"),
            (n, false) => format!("w{n}"),
        };
        let field = |rng: &mut Rng, width: u64| {
            let lsb = rng.below(width);
            let size = 1 + rng.below(width - lsb);
            format!("{lsb}, #{size}")
        };
        let mov_value = |rng: &mut Rng, wide: bool| -> u64 {
            let width = if wide { 64 } else { 32 };
            let mask = if wide { u64::MAX } else { 0xffff_ffff };
            match rng.below(3) {
                0 => rng.below(0x10000) << (16 * rng.below(width / 16)),
                1 => !(rng.below(0x10000) << (16 * rng.below(width / 16))) & mask,
                _ => bitmask_value(rng, width),
            }
        };
        let replacement = match key {
            "X" => gpr(rng, true),
            "W" => gpr(rng, false),
            "XS" => match rng.below(32) {
                31 => "sp".to_string(),
                n => format!("x{n}"),
            },
            "T" => format!("x{}", 9 + rng.below(20)),
            "TW" => format!("w{}", 9 + rng.below(20)),
            "B" => base_name.clone(),
            "Q" => format!("q{}", rng.below(32)),
            "D" => format!("d{}", rng.below(32)),
            "S" => format!("s{}", rng.below(32)),
            "H" => format!("h{}", rng.below(32)),
            "I12" => rng.below(4096).to_string(),
            "I16" => rng.below(0x10000).to_string(),
            "I5" => rng.below(32).to_string(),
            "I4" => rng.below(16).to_string(),
            "I8" => rng.below(256).to_string(),
            "NZCV" => rng.below(16).to_string(),
            "S6" => rng.below(64).to_string(),
            "S5" => rng.below(32).to_string(),
            "S3" => rng.below(8).to_string(),
            "R64" => (1 + rng.below(64)).to_string(),
            "R32" => (1 + rng.below(32)).to_string(),
            "R16" => (1 + rng.below(16)).to_string(),
            "R8" => (1 + rng.below(8)).to_string(),
            "H64" => (16 * rng.below(4)).to_string(),
            "H32" => (16 * rng.below(2)).to_string(),
            "L32" => (8 * rng.below(4)).to_string(),
            "L16" => (8 * rng.below(2)).to_string(),
            "FIELD" => field(rng, 64),
            "FIELDW" => field(rng, 32),
            "MOV" => format!("0x{:x}", mov_value(rng, true)),
            "MOVW" => format!("0x{:x}", mov_value(rng, false)),
            "BM" => format!("0x{:x}", bitmask_value(rng, 64)),
            "BMW" => format!("0x{:x}", bitmask_value(rng, 32)),
            "BYTES" => {
                let mut value = 0u64;
                for byte in 0..8 {
                    if rng.below(2) == 1 {
                        value |= 0xff << (8 * byte);
                    }
                }
                format!("0x{value:x}")
            }
            "SIMM9" => (rng.below(512) as i64 - 256).to_string(),
            "O8" => (8 * rng.below(4096)).to_string(),
            "O4" => (4 * rng.below(4096)).to_string(),
            "O2" => (2 * rng.below(4096)).to_string(),
            "O1" => rng.below(4096).to_string(),
            "O16" => (16 * rng.below(4096)).to_string(),
            "P8" => (8 * (rng.below(128) as i64 - 64)).to_string(),
            "P4" => (4 * (rng.below(128) as i64 - 64)).to_string(),
            "P16" => (16 * (rng.below(128) as i64 - 64)).to_string(),
            "CC" => conds[rng.below(16) as usize].to_string(),
            "CS" => conds[rng.below(14) as usize].to_string(),
            "VE1D" => format!("v{}.d[1]", rng.below(32)),
            "VELS" => format!("v{}.s[{}]", rng.below(32), rng.below(4)),
            "VELH" => format!("v{}.h[{}]", rng.below(32), rng.below(8)),
            "VLOWH" => format!("v{}.h[{}]", rng.below(16), rng.below(8)),
            "V" | "VBHS" | "VHS" => {
                let pool: &[&str] = match key {
                    "V" => &arrangements,
                    "VBHS" => &bhs,
                    _ => &hs,
                };
                let arr = *vector_arr.get_or_insert_with(|| pool[rng.below(pool.len() as u64) as usize]);
                format!("v{}.{arr}", rng.below(32))
            }
            list if list.starts_with('L') && list.contains(':') => {
                let (count, arr) = list[1..].split_once(':').expect("list key");
                let count: u64 = count.parse().expect("list count");
                let first = rng.below(32);
                let regs: Vec<String> = (0..count).map(|i| format!("v{}.{arr}", (first + i) % 32)).collect();
                format!("{{ {} }}", regs.join(", "))
            }
            other if other.starts_with('V') && other[1..].starts_with(|c: char| c.is_ascii_digit()) => {
                format!("v{}.{}", rng.below(32), other[1..].to_ascii_lowercase())
            }
            _ => key.to_string(),
        };
        out.push_str(prefix);
        out.push_str(&replacement);
        out.push_str(tail);
    }
    out
}

const GPR_VECTOR_TEMPLATES: &[&str] = &[
    "movd X, R32",
    "movd R32, X",
    "movd X, M",
    "movd M, X",
    "movq X, R64",
    "movq R64, X",
    "vmovd X, R32",
    "vmovd R32, X",
    "vmovq X, R64",
    "vmovq R64, X",
    "pinsrb X, R32, I",
    "pinsrw X, R32, I",
    "pinsrd X, R32, I",
    "pinsrq X, R64, I",
    "pinsrd X, M, I",
    "pinsrb X, M, I",
    "vpinsrd X, X, R32, I",
    "vpinsrq X, X, R64, I",
    "vpinsrw X, X, R32, I",
    "pextrb R32, X, I",
    "pextrd R32, X, I",
    "pextrq R64, X, I",
    "pextrw R32, X, I",
    "pextrd M, X, I",
    "pextrb M, X, I",
    "vpextrd R32, X, I",
    "vpextrq R64, X, I",
    "cvtsi2sd X, R32",
    "cvtsi2sd X, R64",
    "cvtsi2ss X, R32",
    "cvtsi2ss X, R64",
    "cvtsi2sd X, dword ptr M",
    "cvtsi2ss X, qword ptr M",
    "vcvtsi2sd X, X, R64",
    "vcvtsi2ss X, X, R32",
    "cvttsd2si R32, X",
    "cvttsd2si R64, X",
    "cvttss2si R64, X",
    "cvttss2si R32, X",
    "cvtsd2si R64, X",
    "cvtss2si R32, X",
    "cvttsd2si R64, M",
    "vcvttsd2si R32, X",
    "pmovmskb R32, X",
    "pmovmskb R64, X",
    "movmskps R32, X",
    "movmskpd R64, X",
    "vpmovmskb R32, X",
];

fn gpr_vector_line(rng: &mut Rng) -> String {
    let template = rng.pick(GPR_VECTOR_TEMPLATES);
    let mut out = String::new();
    for (index, part) in template.split(", ").enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        let (head, operand) = match part.rsplit_once(' ') {
            Some((head, operand)) if index == 0 => (format!("{head} "), operand),
            Some((head, operand)) => (format!("{head} "), operand),
            None => (String::new(), part),
        };
        out.push_str(&head);
        match operand {
            "X" => out.push_str(&vreg(rng, false, false)),
            "R32" => out.push_str(NAMES32[rng.below(16) as usize]),
            "R64" => out.push_str(NAMES64[rng.below(16) as usize]),
            "M" => out.push_str(&mem(rng, None)),
            "I" => out.push_str(&rng.below(256).to_string()),
            other => out.push_str(other),
        }
    }
    out
}
