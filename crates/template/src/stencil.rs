use nanorust_x86_64::inst::{AluOp, BitCountOp, DoubleShiftOp, ExtendFrom, Scale, ShiftOp, SseOp, UnaryOp};
use nanorust_x86_64::{Cond, Encoder, Gpr, Inst, Mem, Precision, RelocKind, Symbol, SymbolAccess, Width, Xmm};

pub const DISP_SENTINELS: [i32; 4] = [0x4a5b_0101, 0x4a5b_0202, 0x4a5b_0303, 0x4a5b_0404];
pub const IMM32_SENTINEL: i32 = 0x4a5b_0505;
pub const IMM32_NEG_SENTINEL: i32 = -0x4a5b_0505;
pub const IMM64_SENTINEL: i64 = 0x4a5b_0606_4a5b_0707;
pub const IMM8_PROBES: [i32; 2] = [2, 3];
pub const IMM16_PROBES: [i32; 2] = [0x1234, 0x5678];
pub const DISP8_SENTINELS: [[i32; 4]; 2] = [[0x11, 0x22, 0x33, 0x44], [0x55, 0x66, 0x77, 0x08]];
pub const IN_RAX: usize = 1;
pub const KEEP: usize = 2;
pub const DISP8: usize = 4;

thread_local! {
    static DISPS: std::cell::Cell<[i32; 4]> = const { std::cell::Cell::new(DISP_SENTINELS) };
    static BASE: std::cell::Cell<Gpr> = const { std::cell::Cell::new(Gpr::Rbp) };
}

fn base() -> Gpr {
    BASE.with(|base| base.get())
}

pub(crate) fn base_reg() -> Gpr {
    base()
}

fn disp(k: usize) -> i32 {
    DISPS.with(|disps| disps.get()[k])
}
pub const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HoleKind {
    Disp(u8),
    Disp8(u8),
    Imm32,
    Imm64,
    Imm16,
    Imm8,
    Reloc(RelocKind, i64, u8),
}

#[derive(Clone, Copy, Debug)]
pub struct Hole {
    pub at: u16,
    pub kind: HoleKind,
}

#[derive(Clone, Copy, Debug)]
pub struct Stencil {
    pub start: u32,
    pub len: u16,
    pub holes_start: u32,
    pub holes_len: u16,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Shape {
    Bin = 1,
    Shift,
    Div,
    Icmp,
    Select,
    Const32,
    Const64,
    Load,
    Store,
    Copy,
    Zext,
    Sext,
    Unary,
    Overflow,
    StackAddr,
    SymbolLocal,
    SymbolGot,
    ArgLoad,
    RegStore,
    Call,
    CallIndirect,
    Prologue,
    Epilogue,
    Trap,
    Test,
    CmpImm,
    CmpImm64,
    MulHi,
    LoadRax,
    Fbin,
    Fcmp,
    Fsign,
    Fcvt,
    IntToFloat,
    FloatLoad,
    FloatStore,
    RspStore,
    StackAddrAligned,
    AtomicStore,
    AtomicXchg,
    AtomicAdd,
    AtomicLoop,
    AtomicCas,
    Fence,
    Clz,
    Ctz,
    Tls,
    BinImm,
    IcmpImm,
    IcmpFlags,
    IcmpImmFlags,
    LoadSlot,
    StoreSlot,
    StoreSlotImm,
    StoreImm,
    CopySmall,
    SetSmall,
    ShiftImm,
    Popcnt,
    UtoF64,
    FloatToIntSat,
    Bitrev,
    Sext128,
    WideAddSub,
    WideMul,
    WideShift,
    WideOverflow,
    WideIcmp,
    WideSelect,
    WideUnary,
    Fminmax,
    Fcopysign,
    WideMulHi,
    FloatToWideSat,
    VecLoad,
    VecStore,
    Vector,
    VectorShift,
    VectorShiftImm,
    Splat,
    ExtractLane,
    InsertLane,
    Movemask,
    ShuffleHalf,
    X86Vec,
    X86VecImm,
    X86Crc32,
    WideAtomicLoad,
    WideAtomicStore,
    WideAtomicRmw,
    WideAtomicCas,
    OverflowFlags,
    BinImm8,
    IcmpImm8,
    IcmpImmFlags8,
    CmpImm8,
    ArgImm,
    ArgStackAddr,
    ArgFromRax,
    RspStoreImm,
    ByValCopy,
    SetAl,
    ZextRax,
    SextRax,
    TestMem,
    SetZeroSmall,
    AlignRsp,
    Copy128,
    Load128,
    Store128,
    Zero128,
    RspStore128,
    BinImm64,
    BinReg,
    RegCacheStore,
    LoadRaxFromReg,
    IcmpRegFlags,
    LoadCacheReg,
    RegSave,
    RegLoad,
    RegMovImm32,
    RegMovReg,
    HomeBinImm8,
    HomeBinImm,
    HomeBinReg,
    HomeCmpReg,
    LoadSib,
    StoreSib,
    HomeBinSlot,
    HomeLoadBin0,
    HomeLoadBin,
    HomeLoadSibBin0,
    HomeLoadSibBin,
    LoadSibReg0,
    LoadSibReg,
    StoreSibReg0,
    StoreSibReg,
    StoreSibImm0,
    StoreSibImm,
    HomeCmp32,
    RetSlot,
    RetImm,
    RetReg,
    CallStore,
}

pub const ALL_REGS: [Gpr; 11] = [
    Gpr::R8,
    Gpr::R9,
    Gpr::R11,
    Gpr::Rdx,
    Gpr::Rdi,
    Gpr::Rsi,
    Gpr::R12,
    Gpr::R13,
    Gpr::R14,
    Gpr::R15,
    Gpr::Rbx,
];

pub const HOME_REGS: [Gpr; 5] = [Gpr::R12, Gpr::R13, Gpr::R14, Gpr::R15, Gpr::Rbx];

pub const ARG_REGS: [Gpr; 6] = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx, Gpr::R8, Gpr::R9];
pub const BIN_OPS: [AluOp; 5] = [AluOp::Add, AluOp::Sub, AluOp::And, AluOp::Or, AluOp::Xor];
pub const SHIFT_OPS: [ShiftOp; 5] = [ShiftOp::Shl, ShiftOp::Shr, ShiftOp::Sar, ShiftOp::Rol, ShiftOp::Ror];
pub const WIDTHS: [Width; 4] = [Width::W8, Width::W16, Width::W32, Width::W64];
const SCALES: [Scale; 4] = [Scale::S1, Scale::S2, Scale::S4, Scale::S8];
pub const PRECISIONS: [Precision; 2] = [Precision::F32, Precision::F64];
pub type FloatCond = (bool, Cond, Option<(Cond, AluOp)>);
pub const FLOAT_CONDS: [FloatCond; 14] = [
    (false, Cond::E, Some((Cond::Np, AluOp::And))),
    (false, Cond::Ne, None),
    (true, Cond::A, None),
    (true, Cond::Ae, None),
    (false, Cond::A, None),
    (false, Cond::Ae, None),
    (false, Cond::E, None),
    (false, Cond::Ne, Some((Cond::P, AluOp::Or))),
    (false, Cond::B, None),
    (false, Cond::Be, None),
    (true, Cond::B, None),
    (true, Cond::Be, None),
    (false, Cond::Np, None),
    (false, Cond::P, None),
];
pub const CONDS: [Cond; 10] = [
    Cond::E,
    Cond::Ne,
    Cond::L,
    Cond::Le,
    Cond::G,
    Cond::Ge,
    Cond::B,
    Cond::Be,
    Cond::A,
    Cond::Ae,
];

pub const SLOTS_MAX: usize = (Shape::CallStore as usize + 1) << 12;

pub fn key(shape: Shape, a: usize, b: usize, variant: usize) -> usize {
    assert!(a < 32 && b < 16 && variant < 8, "stencil parameters are small");
    ((shape as usize) << 12) | (a << 7) | (b << 3) | variant
}

pub fn chain_in(shape: Shape, a: usize, b: usize) -> bool {
    match shape {
        Shape::Bin
        | Shape::BinImm
        | Shape::BinImm8
        | Shape::BinImm64
        | Shape::BinReg
        | Shape::Icmp
        | Shape::IcmpFlags
        | Shape::IcmpRegFlags
        | Shape::Unary
        | Shape::Copy
        | Shape::Store
        | Shape::StoreSlot
        | Shape::LoadSib
        | Shape::StoreSib
        | Shape::StoreSibReg0
        | Shape::StoreSibReg
        | Shape::Test
        | Shape::Overflow
        | Shape::OverflowFlags => true,
        Shape::Load | Shape::StoreImm => a < 2,
        Shape::IcmpImm | Shape::IcmpImmFlags | Shape::IcmpImm8 | Shape::IcmpImmFlags8 => b >= 2,
        Shape::Shift | Shape::ShiftImm => a == 0 || a >= 3 || b >= 2,
        Shape::Div | Shape::MulHi => b >= 2,
        _ => false,
    }
}

pub fn chain_keep(shape: Shape, a: usize) -> bool {
    match shape {
        Shape::Bin
        | Shape::BinImm
        | Shape::BinImm8
        | Shape::BinImm64
        | Shape::BinReg
        | Shape::IcmpImm
        | Shape::IcmpImm8
        | Shape::LoadSlot
        | Shape::Icmp
        | Shape::Shift
        | Shape::ShiftImm
        | Shape::Unary
        | Shape::Copy
        | Shape::Load
        | Shape::LoadSib
        | Shape::LoadSibReg0
        | Shape::LoadSibReg
        | Shape::CallStore
        | Shape::Zext
        | Shape::Sext
        | Shape::ZextRax
        | Shape::SextRax
        | Shape::StackAddr
        | Shape::StackAddrAligned
        | Shape::SymbolLocal
        | Shape::SymbolGot
        | Shape::Select
        | Shape::Fcmp
        | Shape::Fsign
        | Shape::Clz
        | Shape::Popcnt
        | Shape::AtomicXchg
        | Shape::AtomicAdd
        | Shape::Tls => true,
        Shape::Const64 => a == 0,
        Shape::Div => a < 2,
        Shape::RegStore => a == 6,
        _ => false,
    }
}

fn slot(index: usize) -> Mem {
    Mem::base(base(), disp(index))
}

pub(crate) fn slot_pub(index: usize) -> Mem {
    slot(index)
}

pub(crate) fn load_plain_pub(dst: Gpr, width: usize, src: Mem) -> Inst {
    load_plain(dst, width, src)
}

pub(crate) fn store_pub(index: usize, src: Gpr) -> Inst {
    store(index, src)
}

fn reg_width(width: usize) -> Width {
    if width == 3 { Width::W64 } else { Width::W32 }
}

fn load_plain(dst: Gpr, width: usize, src: Mem) -> Inst {
    match width {
        0 => Inst::MovzxRM {
            from: ExtendFrom::W8,
            to: Width::W32,
            dst,
            src,
        },
        1 => Inst::MovzxRM {
            from: ExtendFrom::W16,
            to: Width::W32,
            dst,
            src,
        },
        2 => Inst::Load {
            width: Width::W32,
            dst,
            src,
        },
        _ => Inst::Load {
            width: Width::W64,
            dst,
            src,
        },
    }
}

fn load_signed(dst: Gpr, width: usize, src: Mem) -> Inst {
    match width {
        0 => Inst::MovsxRM {
            from: ExtendFrom::W8,
            to: Width::W64,
            dst,
            src,
        },
        1 => Inst::MovsxRM {
            from: ExtendFrom::W16,
            to: Width::W64,
            dst,
            src,
        },
        2 => Inst::MovsxRM {
            from: ExtendFrom::W32,
            to: Width::W64,
            dst,
            src,
        },
        _ => Inst::Load {
            width: Width::W64,
            dst,
            src,
        },
    }
}

fn store(index: usize, src: Gpr) -> Inst {
    Inst::Store {
        width: Width::W64,
        dst: slot(index),
        src,
    }
}

fn shape_insts(shape: Shape, a: usize, b: usize) -> (Vec<Inst>, Option<(usize, usize)>) {
    match shape {
        Shape::AtomicLoop => {
            let w = WIDTHS[b];
            let signed = a == 5 || a == 6;
            let narrow = b < 2;
            let extend = if narrow {
                let from = if b == 0 { ExtendFrom::W8 } else { ExtendFrom::W16 };
                Some(if signed {
                    Inst::MovsxRR {
                        from,
                        to: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rax,
                    }
                } else {
                    Inst::MovzxRR {
                        from,
                        to: Width::W32,
                        dst: Gpr::Rax,
                        src: Gpr::Rax,
                    }
                })
            } else {
                None
            };
            let value = if narrow && signed {
                load_signed(Gpr::Rdx, b, slot(1))
            } else {
                load_plain(Gpr::Rdx, b, slot(1))
            };
            let mut insts = vec![load_plain(Gpr::Rcx, 3, slot(0)), value, load_plain(Gpr::Rax, b, slot_rcx_zero())];
            let start = insts.len();
            insts.extend(extend);
            insts.push(Inst::MovRR {
                width: Width::W64,
                dst: Gpr::R8,
                src: Gpr::Rax,
            });
            let cmp_width = if narrow { Width::W64 } else { w };
            match a {
                0..=2 => insts.push(Inst::AluRR {
                    op: [AluOp::And, AluOp::Or, AluOp::Xor][a],
                    width: Width::W64,
                    dst: Gpr::R8,
                    src: Gpr::Rdx,
                }),
                3 => {
                    insts.push(Inst::AluRR {
                        op: AluOp::And,
                        width: Width::W64,
                        dst: Gpr::R8,
                        src: Gpr::Rdx,
                    });
                    insts.push(Inst::Unary {
                        op: UnaryOp::Not,
                        width: Width::W64,
                        dst: Gpr::R8,
                    });
                }
                _ => {
                    let cond = [Cond::L, Cond::G, Cond::B, Cond::A][a - 5];
                    insts.push(Inst::AluRR {
                        op: AluOp::Cmp,
                        width: cmp_width,
                        dst: Gpr::R8,
                        src: Gpr::Rdx,
                    });
                    insts.push(Inst::CmovRR {
                        cond,
                        width: Width::W64,
                        dst: Gpr::R8,
                        src: Gpr::Rdx,
                    });
                }
            }
            insts.push(Inst::LockCmpxchg {
                width: w,
                dst: slot_rcx_zero(),
                src: Gpr::R8,
            });
            let end = insts.len();
            insts.push(store(2, Gpr::Rax));
            (insts, Some((start, end)))
        }
        _ => (single(shape, a, b), None),
    }
}

pub const SHIFT_PROBES: [u8; 2] = [2, 3];

fn shift_imm(a: usize, b: usize, amount: u8) -> Vec<Inst> {
    let op = SHIFT_OPS[a];
    let value = match (op, b) {
        (ShiftOp::Sar, 0 | 1) => load_signed(Gpr::Rax, b, slot(0)),
        _ => load_plain(Gpr::Rax, b, slot(0)),
    };
    let width = match op {
        ShiftOp::Rol | ShiftOp::Ror => WIDTHS[b],
        _ => reg_width(b),
    };
    vec![
        value,
        Inst::ShiftRI {
            op,
            width,
            dst: Gpr::Rax,
            amount,
        },
        store(2, Gpr::Rax),
    ]
}

fn slot_rcx_zero() -> Mem {
    Mem::base(Gpr::Rcx, 0)
}

fn home_bin_imm8_insts(a: usize, b: usize, imm: i32) -> Vec<Inst> {
    vec![Inst::AluRI {
        op: BIN_OPS[a],
        width: Width::W64,
        dst: HOME_REGS[b],
        imm,
    }]
}

fn home_cmp_imm8_insts(a: usize, imm: i32) -> Vec<Inst> {
    vec![Inst::AluRI {
        op: AluOp::Cmp,
        width: Width::W64,
        dst: ALL_REGS[a],
        imm,
    }]
}

fn home_cmp32_imm8_insts(a: usize, imm: i32) -> Vec<Inst> {
    vec![Inst::AluRI {
        op: AluOp::Cmp,
        width: Width::W32,
        dst: ALL_REGS[a],
        imm,
    }]
}

fn bin_imm8_insts(a: usize, b: usize, imm: i32) -> Vec<Inst> {
    let width = if b == 0 { Width::W32 } else { Width::W64 };
    let op = if a < BIN_OPS.len() {
        Inst::AluRI {
            op: BIN_OPS[a],
            width,
            dst: Gpr::Rax,
            imm,
        }
    } else {
        Inst::ImulRRI {
            width,
            dst: Gpr::Rax,
            src: Gpr::Rax,
            imm,
        }
    };
    vec![load_plain(Gpr::Rax, if b == 0 { 2 } else { 3 }, slot(0)), op, store(2, Gpr::Rax)]
}

fn icmp_imm8_insts(shape: Shape, a: usize, b: usize, imm: i32) -> Vec<Inst> {
    let signed = (2..6).contains(&a);
    let load = if b < 2 && signed {
        load_signed(Gpr::Rax, b, slot(0))
    } else {
        load_plain(Gpr::Rax, b, slot(0))
    };
    let mut insts = vec![
        load,
        Inst::AluRI {
            op: AluOp::Cmp,
            width: reg_width(b),
            dst: Gpr::Rax,
            imm,
        },
    ];
    if shape == Shape::IcmpImm8 {
        insts.push(Inst::Setcc {
            cond: CONDS[a],
            dst: Gpr::Rax,
        });
        insts.push(store(2, Gpr::Rax));
    }
    insts
}

fn cmp_imm8_insts(imm: i32) -> Vec<Inst> {
    vec![Inst::AluRI {
        op: AluOp::Cmp,
        width: Width::W64,
        dst: Gpr::Rax,
        imm,
    }]
}

fn store_imm_insts(shape: Shape, a: usize, b: usize, imm: i32) -> Vec<Inst> {
    let w = WIDTHS[b];
    let (dst, mut insts) = if shape == Shape::StoreSlotImm {
        (slot(0), Vec::new())
    } else if a >= 2 {
        let (reg_idx, zero) = if a >= 13 { (a - 13, true) } else { (a - 2, false) };
        let mem = Mem::base(ALL_REGS[reg_idx], if zero { 0 } else { disp(3) });
        (mem, Vec::new())
    } else {
        let mem = if a == 1 {
            Mem::base(Gpr::Rax, 0)
        } else {
            Mem::base(Gpr::Rax, disp(3))
        };
        (mem, vec![load_plain(Gpr::Rax, 3, slot(0))])
    };
    insts.push(Inst::StoreI { width: w, dst, imm });
    insts
}

fn single(shape: Shape, a: usize, b: usize) -> Vec<Inst> {
    let w = WIDTHS.get(b).copied().unwrap_or(Width::W64);
    match shape {
        Shape::Bin => {
            let width = if b == 0 { Width::W32 } else { Width::W64 };
            let wide = if b == 0 { 2 } else { 3 };
            let op = if a < BIN_OPS.len() {
                Inst::AluRM {
                    op: BIN_OPS[a],
                    width,
                    dst: Gpr::Rax,
                    src: slot(1),
                }
            } else {
                Inst::ImulRM {
                    width,
                    dst: Gpr::Rax,
                    src: slot(1),
                }
            };
            vec![load_plain(Gpr::Rax, wide, slot(0)), op, store(2, Gpr::Rax)]
        }
        Shape::BinImm64 => {
            let op = if a < 5 {
                Inst::AluRR {
                    op: BIN_OPS[a],
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Gpr::Rcx,
                }
            } else {
                Inst::ImulRR {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Gpr::Rcx,
                }
            };
            vec![
                load_plain(Gpr::Rax, 3, slot(0)),
                Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rcx,
                    imm: IMM64_SENTINEL,
                },
                op,
                store(2, Gpr::Rax),
            ]
        }
        Shape::BinReg => {
            let src = ALL_REGS[b];
            let op = if a < 5 {
                Inst::AluRR {
                    op: BIN_OPS[a],
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src,
                }
            } else {
                Inst::ImulRR {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src,
                }
            };
            vec![load_plain(Gpr::Rax, 3, slot(0)), op, store(2, Gpr::Rax)]
        }
        Shape::RegCacheStore => {
            vec![Inst::MovRR {
                width: Width::W64,
                dst: ALL_REGS[a],
                src: Gpr::Rax,
            }]
        }
        Shape::LoadRaxFromReg => {
            vec![Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rax,
                src: ALL_REGS[a],
            }]
        }
        Shape::IcmpRegFlags => {
            vec![
                load_plain(Gpr::Rax, 3, slot(0)),
                Inst::AluRR {
                    op: AluOp::Cmp,
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: ALL_REGS[b],
                },
            ]
        }
        Shape::LoadCacheReg => {
            vec![load_plain(ALL_REGS[a], 3, slot(0))]
        }
        Shape::RegSave => {
            vec![store(2, ALL_REGS[a])]
        }
        Shape::RegLoad => {
            vec![load_plain(ALL_REGS[a], 3, slot(0))]
        }
        Shape::RegMovImm32 => {
            let dst = ALL_REGS[a];
            match b {
                0 => vec![Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst,
                    src: dst,
                }],
                1 => vec![Inst::MovRI {
                    width: Width::W32,
                    dst,
                    imm: i64::from(IMM32_SENTINEL),
                }],
                _ => vec![Inst::MovRI {
                    width: Width::W64,
                    dst,
                    imm: i64::from(IMM32_NEG_SENTINEL),
                }],
            }
        }
        Shape::RegMovReg => {
            let dst = ALL_REGS[a];
            let src = if b < ALL_REGS.len() { ALL_REGS[b] } else { Gpr::Rax };
            vec![Inst::MovRR {
                width: Width::W64,
                dst,
                src,
            }]
        }
        Shape::HomeBinImm8 => home_bin_imm8_insts(a, b, IMM8_PROBES[0]),
        Shape::HomeBinImm => {
            vec![Inst::AluRI {
                op: BIN_OPS[a],
                width: Width::W64,
                dst: HOME_REGS[b],
                imm: IMM32_SENTINEL,
            }]
        }
        Shape::HomeBinReg => {
            let op_idx = a / 5;
            let dst = HOME_REGS[a % 5];
            let src = if b < ALL_REGS.len() { ALL_REGS[b] } else { Gpr::Rax };
            if op_idx < 5 {
                vec![Inst::AluRR {
                    op: BIN_OPS[op_idx],
                    width: Width::W64,
                    dst,
                    src,
                }]
            } else {
                vec![Inst::ImulRR {
                    width: Width::W64,
                    dst,
                    src,
                }]
            }
        }
        Shape::HomeCmpReg => match b {
            11 => vec![Inst::TestRR {
                width: Width::W64,
                dst: ALL_REGS[a],
                src: ALL_REGS[a],
            }],
            12 => home_cmp_imm8_insts(a, IMM8_PROBES[0]),
            13 => vec![Inst::AluRI {
                op: AluOp::Cmp,
                width: Width::W64,
                dst: ALL_REGS[a],
                imm: IMM32_SENTINEL,
            }],
            _ => vec![Inst::AluRR {
                op: AluOp::Cmp,
                width: Width::W64,
                dst: ALL_REGS[a],
                src: ALL_REGS[b],
            }],
        },
        Shape::Shift => {
            let op = SHIFT_OPS[a];
            let value = match (op, b) {
                (ShiftOp::Sar, 0 | 1) => load_signed(Gpr::Rax, b, slot(0)),
                _ => load_plain(Gpr::Rax, b, slot(0)),
            };
            let mut insts = vec![value, load_plain(Gpr::Rcx, 2, slot(1))];
            if b < 2 {
                insts.push(Inst::AluRI {
                    op: AluOp::And,
                    width: Width::W32,
                    dst: Gpr::Rcx,
                    imm: if b == 0 { 7 } else { 15 },
                });
            }
            let width = match op {
                ShiftOp::Rol | ShiftOp::Ror => w,
                _ => reg_width(b),
            };
            insts.push(Inst::ShiftRCl { op, width, dst: Gpr::Rax });
            insts.push(store(2, Gpr::Rax));
            insts
        }
        Shape::ShiftImm => shift_imm(a, b, SHIFT_PROBES[0]),
        Shape::Div => {
            let signed = a == 1 || a == 3;
            let remainder = a >= 2;
            let width = reg_width(b);
            let mut insts = if signed {
                vec![load_signed(Gpr::Rax, b, slot(0)), load_signed(Gpr::Rcx, b, slot(1))]
            } else {
                vec![load_plain(Gpr::Rax, b, slot(0)), load_plain(Gpr::Rcx, b, slot(1))]
            };
            if signed {
                insts.push(Inst::SignExtendAccumulator { width });
            } else {
                insts.push(Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::Rdx,
                    src: Gpr::Rdx,
                });
            }
            insts.push(Inst::Unary {
                op: if signed { UnaryOp::Idiv } else { UnaryOp::Div },
                width,
                dst: Gpr::Rcx,
            });
            insts.push(store(2, if remainder { Gpr::Rdx } else { Gpr::Rax }));
            insts
        }
        Shape::MulHi => {
            let signed = a == 1;
            let width = WIDTHS[b];
            let mut insts = vec![
                load_plain(Gpr::Rax, 3, slot(0)),
                load_plain(Gpr::Rcx, 3, slot(1)),
                Inst::Unary {
                    op: if signed { UnaryOp::Imul } else { UnaryOp::Mul },
                    width,
                    dst: Gpr::Rcx,
                },
            ];
            if b == 0 {
                insts.push(Inst::ShiftRI {
                    op: ShiftOp::Shr,
                    width: Width::W32,
                    dst: Gpr::Rax,
                    amount: 8,
                });
                insts.push(store(2, Gpr::Rax));
            } else {
                insts.push(store(2, Gpr::Rdx));
            }
            insts
        }
        Shape::Fcopysign => {
            if b == 0 {
                vec![
                    load_plain(Gpr::Rax, 2, slot(0)),
                    load_plain(Gpr::Rcx, 2, slot(1)),
                    Inst::AluRI {
                        op: AluOp::And,
                        width: Width::W32,
                        dst: Gpr::Rax,
                        imm: i32::MAX,
                    },
                    Inst::AluRI {
                        op: AluOp::And,
                        width: Width::W32,
                        dst: Gpr::Rcx,
                        imm: i32::MIN,
                    },
                    Inst::AluRR {
                        op: AluOp::Or,
                        width: Width::W32,
                        dst: Gpr::Rax,
                        src: Gpr::Rcx,
                    },
                    store(2, Gpr::Rax),
                ]
            } else {
                vec![
                    load_plain(Gpr::Rax, 3, slot(0)),
                    load_plain(Gpr::Rcx, 3, slot(1)),
                    Inst::MovRI {
                        width: Width::W64,
                        dst: Gpr::Rdx,
                        imm: i64::MAX,
                    },
                    Inst::AluRR {
                        op: AluOp::And,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rdx,
                    },
                    Inst::MovRI {
                        width: Width::W64,
                        dst: Gpr::Rdx,
                        imm: i64::MIN,
                    },
                    Inst::AluRR {
                        op: AluOp::And,
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        src: Gpr::Rdx,
                    },
                    Inst::AluRR {
                        op: AluOp::Or,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rcx,
                    },
                    store(2, Gpr::Rax),
                ]
            }
        }
        Shape::WideMulHi => {
            let signed = a == 1;
            let mut insts = vec![
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R8,
                    src: slot(0),
                },
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R9,
                    src: slot(1),
                },
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R10,
                    src: slot(2),
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Mem::base(Gpr::R8, 0),
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rcx,
                    src: Mem::base(Gpr::R9, 0),
                },
                Inst::Unary {
                    op: UnaryOp::Mul,
                    width: Width::W64,
                    dst: Gpr::Rcx,
                },
                Inst::MovRR {
                    width: Width::W64,
                    dst: Gpr::R11,
                    src: Gpr::Rdx,
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Mem::base(Gpr::R8, 0),
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rcx,
                    src: Mem::base(Gpr::R9, 8),
                },
                Inst::Unary {
                    op: UnaryOp::Mul,
                    width: Width::W64,
                    dst: Gpr::Rcx,
                },
                Inst::AluRR {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Gpr::R11,
                },
                Inst::AluRI {
                    op: AluOp::Adc,
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    imm: 0,
                },
                Inst::MovRR {
                    width: Width::W64,
                    dst: Gpr::Rsi,
                    src: Gpr::Rax,
                },
                Inst::MovRR {
                    width: Width::W64,
                    dst: Gpr::Rdi,
                    src: Gpr::Rdx,
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Mem::base(Gpr::R8, 8),
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rcx,
                    src: Mem::base(Gpr::R9, 0),
                },
                Inst::Unary {
                    op: UnaryOp::Mul,
                    width: Width::W64,
                    dst: Gpr::Rcx,
                },
                Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::R11,
                    src: Gpr::R11,
                },
                Inst::AluRR {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: Gpr::Rsi,
                    src: Gpr::Rax,
                },
                Inst::AluRR {
                    op: AluOp::Adc,
                    width: Width::W64,
                    dst: Gpr::Rdi,
                    src: Gpr::Rdx,
                },
                Inst::AluRI {
                    op: AluOp::Adc,
                    width: Width::W64,
                    dst: Gpr::R11,
                    imm: 0,
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Mem::base(Gpr::R8, 8),
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rcx,
                    src: Mem::base(Gpr::R9, 8),
                },
                Inst::Unary {
                    op: UnaryOp::Mul,
                    width: Width::W64,
                    dst: Gpr::Rcx,
                },
                Inst::AluRR {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Gpr::Rdi,
                },
                Inst::AluRR {
                    op: AluOp::Adc,
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    src: Gpr::R11,
                },
            ];
            if signed {
                insts.extend([
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        src: Mem::base(Gpr::R8, 8),
                    },
                    Inst::ShiftRI {
                        op: ShiftOp::Sar,
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        amount: 63,
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rsi,
                        src: Mem::base(Gpr::R9, 0),
                    },
                    Inst::AluRR {
                        op: AluOp::And,
                        width: Width::W64,
                        dst: Gpr::Rsi,
                        src: Gpr::Rcx,
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rdi,
                        src: Mem::base(Gpr::R9, 8),
                    },
                    Inst::AluRR {
                        op: AluOp::And,
                        width: Width::W64,
                        dst: Gpr::Rdi,
                        src: Gpr::Rcx,
                    },
                    Inst::AluRR {
                        op: AluOp::Sub,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rsi,
                    },
                    Inst::AluRR {
                        op: AluOp::Sbb,
                        width: Width::W64,
                        dst: Gpr::Rdx,
                        src: Gpr::Rdi,
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        src: Mem::base(Gpr::R9, 8),
                    },
                    Inst::ShiftRI {
                        op: ShiftOp::Sar,
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        amount: 63,
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rsi,
                        src: Mem::base(Gpr::R8, 0),
                    },
                    Inst::AluRR {
                        op: AluOp::And,
                        width: Width::W64,
                        dst: Gpr::Rsi,
                        src: Gpr::Rcx,
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rdi,
                        src: Mem::base(Gpr::R8, 8),
                    },
                    Inst::AluRR {
                        op: AluOp::And,
                        width: Width::W64,
                        dst: Gpr::Rdi,
                        src: Gpr::Rcx,
                    },
                    Inst::AluRR {
                        op: AluOp::Sub,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rsi,
                    },
                    Inst::AluRR {
                        op: AluOp::Sbb,
                        width: Width::W64,
                        dst: Gpr::Rdx,
                        src: Gpr::Rdi,
                    },
                ]);
            }
            insts.extend([
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 0),
                    src: Gpr::Rax,
                },
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 8),
                    src: Gpr::Rdx,
                },
            ]);
            insts
        }
        Shape::Icmp => vec![
            load_plain(Gpr::Rax, 3, slot(0)),
            Inst::AluRM {
                op: AluOp::Cmp,
                width: w,
                dst: Gpr::Rax,
                src: slot(1),
            },
            Inst::Setcc {
                cond: CONDS[a],
                dst: Gpr::Rax,
            },
            store(2, Gpr::Rax),
        ],
        Shape::Select => vec![
            load_plain(Gpr::Rcx, 3, slot(3)),
            Inst::TestRR {
                width: w,
                dst: Gpr::Rcx,
                src: Gpr::Rcx,
            },
            load_plain(Gpr::Rax, 3, slot(0)),
            Inst::CmovRM {
                cond: Cond::E,
                width: Width::W64,
                dst: Gpr::Rax,
                src: slot(1),
            },
            store(2, Gpr::Rax),
        ],
        Shape::Const32 => vec![Inst::StoreI {
            width: Width::W64,
            dst: slot(2),
            imm: IMM32_SENTINEL,
        }],
        Shape::Const64 => {
            let reg = if a == 0 { Gpr::Rax } else { Gpr::Rcx };
            vec![
                Inst::MovRI {
                    width: Width::W64,
                    dst: reg,
                    imm: IMM64_SENTINEL,
                },
                store(2, reg),
            ]
        }
        Shape::Load => {
            if a >= 2 {
                let (reg_idx, zero) = if a >= 13 { (a - 13, true) } else { (a - 2, false) };
                vec![
                    load_plain(Gpr::Rax, b, Mem::base(ALL_REGS[reg_idx], if zero { 0 } else { disp(3) })),
                    store(2, Gpr::Rax),
                ]
            } else {
                vec![
                    load_plain(Gpr::Rax, 3, slot(0)),
                    load_plain(Gpr::Rax, b, Mem::base(Gpr::Rax, if a == 1 { 0 } else { disp(3) })),
                    store(2, Gpr::Rax),
                ]
            }
        }
        Shape::Store => {
            if a >= 2 {
                let (reg_idx, zero) = if a >= 13 { (a - 13, true) } else { (a - 2, false) };
                vec![
                    load_plain(Gpr::Rax, 3, slot(1)),
                    Inst::Store {
                        width: w,
                        dst: Mem::base(ALL_REGS[reg_idx], if zero { 0 } else { disp(3) }),
                        src: Gpr::Rax,
                    },
                ]
            } else {
                vec![
                    load_plain(Gpr::Rax, 3, slot(1)),
                    load_plain(Gpr::Rcx, 3, slot(0)),
                    Inst::Store {
                        width: w,
                        dst: if a == 1 { slot_rcx_zero() } else { slot_rcx() },
                        src: Gpr::Rax,
                    },
                ]
            }
        }
        Shape::LoadSib => {
            let breg = ALL_REGS[a & 15];
            let zero = a >= 16;
            let scale = SCALES[b >> 2];
            let width_idx = b & 3;
            vec![
                load_plain(Gpr::Rax, 3, slot(0)),
                load_plain(
                    Gpr::Rax,
                    width_idx,
                    Mem::Base {
                        base: breg,
                        index: Some((Gpr::Rax, scale)),
                        disp: if zero { 0 } else { disp(3) },
                    },
                ),
                store(2, Gpr::Rax),
            ]
        }
        Shape::StoreSib => {
            let breg = ALL_REGS[a & 15];
            let zero = a >= 16;
            let scale = SCALES[b >> 2];
            let sw = WIDTHS[b & 3];
            vec![
                load_plain(Gpr::Rax, 3, slot(1)),
                load_plain(Gpr::Rcx, 3, slot(0)),
                Inst::Store {
                    width: sw,
                    dst: Mem::Base {
                        base: breg,
                        index: Some((Gpr::Rcx, scale)),
                        disp: if zero { 0 } else { disp(3) },
                    },
                    src: Gpr::Rax,
                },
            ]
        }
        Shape::HomeBinSlot => {
            let op_idx = a / 5;
            let dst = HOME_REGS[a % 5];
            let width = if b == 0 { Width::W64 } else { Width::W32 };
            if op_idx < 5 {
                vec![Inst::AluRM {
                    op: BIN_OPS[op_idx],
                    width,
                    dst,
                    src: slot(0),
                }]
            } else {
                vec![Inst::ImulRM { width, dst, src: slot(0) }]
            }
        }
        Shape::HomeLoadBin0 | Shape::HomeLoadBin => {
            let op_idx = a / 5;
            let dst = HOME_REGS[a % 5];
            let src = Mem::base(ALL_REGS[b], if shape == Shape::HomeLoadBin0 { 0 } else { disp(3) });
            if op_idx < 5 {
                vec![Inst::AluRM {
                    op: BIN_OPS[op_idx],
                    width: Width::W64,
                    dst,
                    src,
                }]
            } else {
                vec![Inst::ImulRM {
                    width: Width::W64,
                    dst,
                    src,
                }]
            }
        }
        Shape::HomeLoadSibBin0 | Shape::HomeLoadSibBin => {
            let dst = HOME_REGS[a / 5];
            let idx = HOME_REGS[a % 5];
            let base = HOME_REGS[b / 3];
            let op = match b % 3 {
                0 => AluOp::Add,
                1 => AluOp::Sub,
                _ => AluOp::Xor,
            };
            vec![Inst::AluRM {
                op,
                width: Width::W64,
                dst,
                src: Mem::Base {
                    base,
                    index: Some((idx, Scale::S8)),
                    disp: if shape == Shape::HomeLoadSibBin0 { 0 } else { disp(3) },
                },
            }]
        }
        Shape::LoadSibReg0 | Shape::LoadSibReg => {
            let idx = HOME_REGS[a / 5];
            let base = HOME_REGS[a % 5];
            let scale = SCALES[b >> 2];
            let width_idx = b & 3;
            vec![
                load_plain(
                    Gpr::Rax,
                    width_idx,
                    Mem::Base {
                        base,
                        index: Some((idx, scale)),
                        disp: if shape == Shape::LoadSibReg0 { 0 } else { disp(3) },
                    },
                ),
                store(2, Gpr::Rax),
            ]
        }
        Shape::StoreSibReg0 | Shape::StoreSibReg => {
            let idx = HOME_REGS[a / 5];
            let base = HOME_REGS[a % 5];
            let scale = SCALES[b >> 2];
            let sw = WIDTHS[b & 3];
            vec![
                load_plain(Gpr::Rax, 3, slot(1)),
                Inst::Store {
                    width: sw,
                    dst: Mem::Base {
                        base,
                        index: Some((idx, scale)),
                        disp: if shape == Shape::StoreSibReg0 { 0 } else { disp(3) },
                    },
                    src: Gpr::Rax,
                },
            ]
        }
        Shape::StoreSibImm0 | Shape::StoreSibImm => {
            let idx = HOME_REGS[a / 5];
            let base = HOME_REGS[a % 5];
            let scale = SCALES[b >> 2];
            let sw = WIDTHS[b & 3];
            vec![Inst::StoreI {
                width: sw,
                dst: Mem::Base {
                    base,
                    index: Some((idx, scale)),
                    disp: if shape == Shape::StoreSibImm0 { 0 } else { disp(3) },
                },
                imm: IMM32_SENTINEL,
            }]
        }
        Shape::HomeCmp32 => match b {
            11 => vec![Inst::TestRR {
                width: Width::W32,
                dst: ALL_REGS[a],
                src: ALL_REGS[a],
            }],
            12 => home_cmp32_imm8_insts(a, IMM8_PROBES[0]),
            13 => vec![Inst::AluRI {
                op: AluOp::Cmp,
                width: Width::W32,
                dst: ALL_REGS[a],
                imm: IMM32_SENTINEL,
            }],
            _ => vec![Inst::AluRR {
                op: AluOp::Cmp,
                width: Width::W32,
                dst: ALL_REGS[a],
                src: ALL_REGS[b],
            }],
        },
        Shape::RetSlot => {
            let load = match a {
                0..=3 => load_plain(Gpr::Rax, a, slot(0)),
                _ => load_signed(Gpr::Rax, a - 4, slot(0)),
            };
            if b != 0 {
                vec![load, Inst::Ret]
            } else {
                vec![
                    load,
                    Inst::MovRR {
                        width: Width::W64,
                        dst: Gpr::Rsp,
                        src: Gpr::Rbp,
                    },
                    Inst::Pop { dst: Gpr::Rbp },
                    Inst::Ret,
                ]
            }
        }
        Shape::RetImm => {
            let load = match a {
                0 => Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::Rax,
                    src: Gpr::Rax,
                },
                1 => Inst::MovRI {
                    width: Width::W32,
                    dst: Gpr::Rax,
                    imm: i64::from(IMM32_SENTINEL),
                },
                2 => Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    imm: i64::from(IMM32_NEG_SENTINEL),
                },
                _ => Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    imm: IMM64_SENTINEL,
                },
            };
            if b != 0 {
                vec![load, Inst::Ret]
            } else {
                vec![
                    load,
                    Inst::MovRR {
                        width: Width::W64,
                        dst: Gpr::Rsp,
                        src: Gpr::Rbp,
                    },
                    Inst::Pop { dst: Gpr::Rbp },
                    Inst::Ret,
                ]
            }
        }
        Shape::RetReg => {
            let mov = Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rax,
                src: ALL_REGS[a],
            };
            if b != 0 {
                vec![mov, Inst::Ret]
            } else {
                vec![
                    mov,
                    Inst::MovRR {
                        width: Width::W64,
                        dst: Gpr::Rsp,
                        src: Gpr::Rbp,
                    },
                    Inst::Pop { dst: Gpr::Rbp },
                    Inst::Ret,
                ]
            }
        }
        Shape::CallStore => vec![Inst::Call { target: Symbol(0) }, store(2, Gpr::Rax)],
        Shape::Copy => vec![load_plain(Gpr::Rax, 3, slot(0)), store(2, Gpr::Rax)],
        Shape::Zext => vec![load_plain(Gpr::Rax, b, slot(0)), store(2, Gpr::Rax)],
        Shape::Sext => vec![load_signed(Gpr::Rax, b, slot(0)), store(2, Gpr::Rax)],
        Shape::Unary => {
            let mut insts = vec![load_plain(Gpr::Rax, 3, slot(0))];
            insts.push(match a {
                0 => Inst::Unary {
                    op: UnaryOp::Neg,
                    width: Width::W64,
                    dst: Gpr::Rax,
                },
                1 => Inst::Unary {
                    op: UnaryOp::Not,
                    width: Width::W64,
                    dst: Gpr::Rax,
                },
                _ if b == 1 => Inst::ShiftRI {
                    op: ShiftOp::Rol,
                    width: Width::W16,
                    dst: Gpr::Rax,
                    amount: 8,
                },
                _ => Inst::Bswap {
                    width: reg_width(b),
                    dst: Gpr::Rax,
                },
            });
            insts.push(store(2, Gpr::Rax));
            insts
        }
        Shape::Overflow | Shape::OverflowFlags => {
            let mut insts = vec![load_plain(Gpr::Rax, 3, slot(0))];
            let cond = match a {
                0 | 2 => Cond::B,
                _ => Cond::O,
            };
            match a {
                0 | 1 => insts.push(Inst::AluRM {
                    op: AluOp::Add,
                    width: w,
                    dst: Gpr::Rax,
                    src: slot(1),
                }),
                2 | 3 => insts.push(Inst::AluRM {
                    op: AluOp::Sub,
                    width: w,
                    dst: Gpr::Rax,
                    src: slot(1),
                }),
                4 => {
                    insts.push(load_plain(Gpr::Rcx, 3, slot(1)));
                    insts.push(Inst::Unary {
                        op: UnaryOp::Mul,
                        width: w,
                        dst: Gpr::Rcx,
                    });
                }
                _ => {
                    insts.push(load_plain(Gpr::Rcx, 3, slot(1)));
                    insts.push(Inst::Unary {
                        op: UnaryOp::Imul,
                        width: w,
                        dst: Gpr::Rcx,
                    });
                }
            }
            if shape == Shape::Overflow {
                insts.push(Inst::Setcc { cond, dst: Gpr::Rcx });
            }
            insts.push(store(2, Gpr::Rax));
            if shape == Shape::Overflow {
                insts.push(store(3, Gpr::Rcx));
            }
            insts
        }
        Shape::StackAddr => vec![
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::Rax,
                src: slot(0),
            },
            store(2, Gpr::Rax),
        ],
        Shape::SymbolLocal => vec![
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::Rax,
                src: Mem::Symbol {
                    symbol: Symbol(0),
                    addend: 0,
                    access: SymbolAccess::Direct,
                },
            },
            store(2, Gpr::Rax),
        ],
        Shape::SymbolGot => {
            let mut insts = vec![Inst::Load {
                width: Width::W64,
                dst: Gpr::Rax,
                src: Mem::Symbol {
                    symbol: Symbol(0),
                    addend: 0,
                    access: SymbolAccess::Got,
                },
            }];
            if a != 0 {
                insts.push(Inst::AluRI {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: Gpr::Rax,
                    imm: IMM32_SENTINEL,
                });
            }
            insts.push(store(2, Gpr::Rax));
            insts
        }
        Shape::ArgLoad => {
            let dst = if a < ARG_REGS.len() { ARG_REGS[a] } else { Gpr::Rax };
            match b {
                0..=3 => vec![load_plain(dst, b, slot(0))],
                _ => vec![load_signed(dst, b - 4, slot(0))],
            }
        }
        Shape::RegStore => {
            let src = match a {
                0..6 => ARG_REGS[a],
                6 => Gpr::Rax,
                _ => Gpr::Rdx,
            };
            vec![store(2, src)]
        }
        Shape::Call => vec![Inst::Call { target: Symbol(0) }],
        Shape::CallIndirect => vec![load_plain(Gpr::R11, 3, slot(0)), Inst::CallR { target: Gpr::R11 }],
        Shape::Prologue => vec![
            Inst::Push { src: Gpr::Rbp },
            Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rbp,
                src: Gpr::Rsp,
            },
            Inst::AluRI {
                op: AluOp::Sub,
                width: Width::W64,
                dst: Gpr::Rsp,
                imm: IMM32_SENTINEL,
            },
        ],
        Shape::AlignRsp => vec![Inst::AluRI {
            op: AluOp::And,
            width: Width::W64,
            dst: Gpr::Rsp,
            imm: IMM32_SENTINEL,
        }],
        Shape::Copy128 => vec![
            Inst::LoadVector {
                dst: Xmm::new(0),
                src: slot(0),
            },
            Inst::StoreVector {
                dst: slot(2),
                src: Xmm::new(0),
            },
        ],
        Shape::Load128 => {
            let addr = if a != 0 { Mem::base(Gpr::Rcx, 0) } else { slot_rcx() };
            vec![
                load_plain(Gpr::Rcx, 3, slot(0)),
                Inst::LoadVector {
                    dst: Xmm::new(0),
                    src: addr,
                },
                Inst::StoreVector {
                    dst: slot(2),
                    src: Xmm::new(0),
                },
            ]
        }
        Shape::Store128 => {
            let addr = if a != 0 { Mem::base(Gpr::Rcx, 0) } else { slot_rcx() };
            vec![
                load_plain(Gpr::Rcx, 3, slot(0)),
                Inst::LoadVector {
                    dst: Xmm::new(0),
                    src: slot(1),
                },
                Inst::StoreVector {
                    dst: addr,
                    src: Xmm::new(0),
                },
            ]
        }
        Shape::Zero128 => vec![
            Inst::Pxor {
                dst: Xmm::new(0),
                src: Xmm::new(0),
            },
            Inst::StoreVector {
                dst: slot(2),
                src: Xmm::new(0),
            },
        ],
        Shape::RspStore128 => vec![
            Inst::LoadVector {
                dst: Xmm::new(0),
                src: slot(0),
            },
            Inst::StoreVector {
                dst: Mem::base(Gpr::Rsp, disp(2)),
                src: Xmm::new(0),
            },
        ],
        Shape::Epilogue => vec![
            Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rsp,
                src: Gpr::Rbp,
            },
            Inst::Pop { dst: Gpr::Rbp },
            Inst::Ret,
        ],
        Shape::Trap => vec![Inst::Ud2],
        Shape::LoadRax => vec![load_plain(Gpr::Rax, b, slot(0))],
        Shape::Fbin => {
            let precision = PRECISIONS[b];
            let op = [SseOp::Add, SseOp::Sub, SseOp::Mul, SseOp::Div][a];
            vec![
                Inst::LoadScalar {
                    precision,
                    dst: Xmm::new(0),
                    src: slot(0),
                },
                Inst::SseRM {
                    op,
                    precision,
                    dst: Xmm::new(0),
                    src: slot(1),
                },
                Inst::StoreScalar {
                    precision: Precision::F64,
                    dst: slot(2),
                    src: Xmm::new(0),
                },
            ]
        }
        Shape::Fcmp => {
            let precision = PRECISIONS[b];
            let (swap, cond, extra) = FLOAT_CONDS[a];
            let (left, right) = if swap { (slot(1), slot(0)) } else { (slot(0), slot(1)) };
            let mut insts = vec![
                Inst::LoadScalar {
                    precision,
                    dst: Xmm::new(0),
                    src: left,
                },
                Inst::UcomiRM {
                    precision,
                    left: Xmm::new(0),
                    right,
                },
                Inst::Setcc { cond, dst: Gpr::Rax },
            ];
            if let Some((parity, op)) = extra {
                insts.push(Inst::Setcc {
                    cond: parity,
                    dst: Gpr::Rcx,
                });
                insts.push(Inst::AluRR {
                    op,
                    width: Width::W32,
                    dst: Gpr::Rax,
                    src: Gpr::Rcx,
                });
            }
            insts.push(store(2, Gpr::Rax));
            insts
        }
        Shape::Fsign => {
            let negate = a == 0;
            let op = if negate { AluOp::Xor } else { AluOp::And };
            if b == 0 {
                vec![
                    load_plain(Gpr::Rax, 2, slot(0)),
                    Inst::AluRI {
                        op,
                        width: Width::W32,
                        dst: Gpr::Rax,
                        imm: if negate { i32::MIN } else { i32::MAX },
                    },
                    store(2, Gpr::Rax),
                ]
            } else {
                vec![
                    load_plain(Gpr::Rax, 3, slot(0)),
                    Inst::MovRI {
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        imm: if negate { i64::MIN } else { i64::MAX },
                    },
                    Inst::AluRR {
                        op,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rcx,
                    },
                    store(2, Gpr::Rax),
                ]
            }
        }
        Shape::Fcvt => {
            let mut insts = vec![Inst::LoadScalar {
                precision: PRECISIONS[b],
                dst: Xmm::new(0),
                src: slot(0),
            }];
            match a {
                0 => insts.push(Inst::CvtFloatToFloat {
                    from: PRECISIONS[b],
                    dst: Xmm::new(0),
                    src: Xmm::new(0),
                }),
                _ => insts.push(Inst::SseRR {
                    op: SseOp::Sqrt,
                    precision: PRECISIONS[b],
                    dst: Xmm::new(0),
                    src: Xmm::new(0),
                }),
            }
            insts.push(Inst::StoreScalar {
                precision: Precision::F64,
                dst: slot(2),
                src: Xmm::new(0),
            });
            insts
        }
        Shape::IntToFloat => {
            let (signed, width) = (a / 4 == 1, a % 4);
            let load = if signed {
                load_signed(Gpr::Rax, width, slot(0))
            } else {
                load_plain(Gpr::Rax, width, slot(0))
            };
            vec![
                load,
                Inst::CvtIntToFloat {
                    width: Width::W64,
                    precision: PRECISIONS[b],
                    dst: Xmm::new(0),
                    src: Gpr::Rax,
                },
                Inst::StoreScalar {
                    precision: Precision::F64,
                    dst: slot(2),
                    src: Xmm::new(0),
                },
            ]
        }
        Shape::StackAddrAligned => vec![
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::Rax,
                src: slot(0),
            },
            Inst::AluRI {
                op: AluOp::And,
                width: Width::W64,
                dst: Gpr::Rax,
                imm: IMM32_SENTINEL,
            },
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::Rax,
                src: Mem::base(Gpr::Rax, disp(1)),
            },
            store(2, Gpr::Rax),
        ],
        Shape::AtomicLoop => unreachable!("loops are built by shape_insts"),
        Shape::AtomicStore | Shape::AtomicXchg => {
            let mut insts = vec![
                load_plain(Gpr::Rcx, 3, slot(0)),
                load_plain(Gpr::Rax, 3, slot(1)),
                Inst::XchgMR {
                    width: w,
                    dst: slot_rcx_zero(),
                    src: Gpr::Rax,
                },
            ];
            if shape == Shape::AtomicXchg {
                insts.push(store(2, Gpr::Rax));
            }
            insts
        }
        Shape::AtomicAdd => {
            let mut insts = vec![load_plain(Gpr::Rcx, 3, slot(0)), load_plain(Gpr::Rax, 3, slot(1))];
            if a == 1 {
                insts.push(Inst::Unary {
                    op: UnaryOp::Neg,
                    width: Width::W64,
                    dst: Gpr::Rax,
                });
            }
            insts.push(Inst::LockXadd {
                width: w,
                dst: slot_rcx_zero(),
                src: Gpr::Rax,
            });
            insts.push(store(2, Gpr::Rax));
            insts
        }
        Shape::AtomicCas => vec![
            load_plain(Gpr::Rcx, 3, slot(0)),
            load_plain(Gpr::Rax, 3, slot(1)),
            load_plain(Gpr::Rdx, 3, slot(3)),
            Inst::LockCmpxchg {
                width: w,
                dst: slot_rcx_zero(),
                src: Gpr::Rdx,
            },
            store(2, Gpr::Rax),
            Inst::Setcc {
                cond: Cond::E,
                dst: Gpr::Rax,
            },
            Inst::Store {
                width: Width::W64,
                dst: Mem::base(base(), IMM32_SENTINEL),
                src: Gpr::Rax,
            },
        ],
        Shape::Fence => vec![Inst::Mfence],
        Shape::Clz => {
            let bits = 8i64 << b;
            vec![
                load_plain(Gpr::Rax, b, slot(0)),
                Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    imm: -1,
                },
                Inst::BitCount {
                    op: BitCountOp::Bsr,
                    width: Width::W64,
                    dst: Gpr::Rcx,
                    src: Gpr::Rax,
                },
                Inst::CmovRR {
                    cond: Cond::E,
                    width: Width::W64,
                    dst: Gpr::Rcx,
                    src: Gpr::Rdx,
                },
                Inst::MovRI {
                    width: Width::W32,
                    dst: Gpr::Rax,
                    imm: bits - 1,
                },
                Inst::AluRR {
                    op: AluOp::Sub,
                    width: Width::W32,
                    dst: Gpr::Rax,
                    src: Gpr::Rcx,
                },
                store(2, Gpr::Rax),
            ]
        }
        Shape::Ctz => vec![
            load_plain(Gpr::Rax, b, slot(0)),
            Inst::MovRI {
                width: Width::W32,
                dst: Gpr::Rdx,
                imm: 8i64 << b,
            },
            Inst::BitCount {
                op: BitCountOp::Bsf,
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::Rax,
            },
            Inst::CmovRR {
                cond: Cond::E,
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::Rdx,
            },
            store(2, Gpr::Rcx),
        ],
        Shape::Popcnt => vec![
            load_plain(Gpr::Rax, b, slot(0)),
            Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::Rax,
            },
            Inst::ShiftRI {
                op: ShiftOp::Shr,
                width: Width::W64,
                dst: Gpr::Rcx,
                amount: 1,
            },
            Inst::MovRI {
                width: Width::W64,
                dst: Gpr::Rdx,
                imm: 0x5555_5555_5555_5555,
            },
            Inst::AluRR {
                op: AluOp::And,
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::Rdx,
            },
            Inst::AluRR {
                op: AluOp::Sub,
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::Rcx,
            },
            Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::Rax,
            },
            Inst::ShiftRI {
                op: ShiftOp::Shr,
                width: Width::W64,
                dst: Gpr::Rcx,
                amount: 2,
            },
            Inst::MovRI {
                width: Width::W64,
                dst: Gpr::Rdx,
                imm: 0x3333_3333_3333_3333,
            },
            Inst::AluRR {
                op: AluOp::And,
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::Rdx,
            },
            Inst::AluRR {
                op: AluOp::And,
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::Rdx,
            },
            Inst::AluRR {
                op: AluOp::Add,
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::Rcx,
            },
            Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::Rax,
            },
            Inst::ShiftRI {
                op: ShiftOp::Shr,
                width: Width::W64,
                dst: Gpr::Rcx,
                amount: 4,
            },
            Inst::AluRR {
                op: AluOp::Add,
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::Rcx,
            },
            Inst::MovRI {
                width: Width::W64,
                dst: Gpr::Rdx,
                imm: 0x0f0f_0f0f_0f0f_0f0f,
            },
            Inst::AluRR {
                op: AluOp::And,
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::Rdx,
            },
            Inst::MovRI {
                width: Width::W64,
                dst: Gpr::Rdx,
                imm: 0x0101_0101_0101_0101,
            },
            Inst::ImulRR {
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::Rdx,
            },
            Inst::ShiftRI {
                op: ShiftOp::Shr,
                width: Width::W64,
                dst: Gpr::Rax,
                amount: 56,
            },
            store(2, Gpr::Rax),
        ],
        Shape::Tls => vec![
            Inst::TlsGd {
                symbol: Symbol(0),
                get_addr: Symbol(1),
            },
            store(2, Gpr::Rax),
        ],
        Shape::BinImm => {
            let width = if b == 0 { Width::W32 } else { Width::W64 };
            let op = if a < BIN_OPS.len() {
                Inst::AluRI {
                    op: BIN_OPS[a],
                    width,
                    dst: Gpr::Rax,
                    imm: IMM32_SENTINEL,
                }
            } else {
                Inst::ImulRRI {
                    width,
                    dst: Gpr::Rax,
                    src: Gpr::Rax,
                    imm: IMM32_SENTINEL,
                }
            };
            vec![load_plain(Gpr::Rax, if b == 0 { 2 } else { 3 }, slot(0)), op, store(2, Gpr::Rax)]
        }
        Shape::IcmpImm | Shape::IcmpImmFlags => {
            let signed = (2..6).contains(&a);
            let load = if b < 2 && signed {
                load_signed(Gpr::Rax, b, slot(0))
            } else {
                load_plain(Gpr::Rax, b, slot(0))
            };
            let mut insts = vec![
                load,
                Inst::AluRI {
                    op: AluOp::Cmp,
                    width: reg_width(b),
                    dst: Gpr::Rax,
                    imm: IMM32_SENTINEL,
                },
            ];
            if shape == Shape::IcmpImm {
                insts.push(Inst::Setcc {
                    cond: CONDS[a],
                    dst: Gpr::Rax,
                });
                insts.push(store(2, Gpr::Rax));
            }
            insts
        }
        Shape::IcmpFlags => vec![
            load_plain(Gpr::Rax, 3, slot(0)),
            Inst::AluRM {
                op: AluOp::Cmp,
                width: w,
                dst: Gpr::Rax,
                src: slot(1),
            },
        ],
        Shape::LoadSlot => vec![load_plain(Gpr::Rax, b, slot(0)), store(2, Gpr::Rax)],
        Shape::StoreSlot => vec![
            load_plain(Gpr::Rax, 3, slot(1)),
            Inst::Store {
                width: w,
                dst: slot(0),
                src: Gpr::Rax,
            },
        ],
        Shape::StoreSlotImm | Shape::StoreImm => {
            let imm = match b {
                0 => IMM8_PROBES[0],
                1 => IMM16_PROBES[0],
                _ => IMM32_SENTINEL,
            };
            store_imm_insts(shape, a, b, imm)
        }
        Shape::BinImm8 => bin_imm8_insts(a, b, IMM8_PROBES[0]),
        Shape::IcmpImm8 | Shape::IcmpImmFlags8 => icmp_imm8_insts(shape, a, b, IMM8_PROBES[0]),
        Shape::CmpImm8 => cmp_imm8_insts(IMM8_PROBES[0]),
        Shape::ArgImm => {
            let dst = if a < ARG_REGS.len() { ARG_REGS[a] } else { Gpr::Rax };
            match b {
                0 => vec![Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst,
                    src: dst,
                }],
                1 => vec![Inst::MovRI {
                    width: Width::W32,
                    dst,
                    imm: i64::from(IMM32_SENTINEL),
                }],
                2 => vec![Inst::MovRI {
                    width: Width::W64,
                    dst,
                    imm: i64::from(IMM32_NEG_SENTINEL),
                }],
                _ => vec![Inst::MovRI {
                    width: Width::W64,
                    dst,
                    imm: IMM64_SENTINEL,
                }],
            }
        }
        Shape::ArgStackAddr => {
            let dst = if a < ARG_REGS.len() { ARG_REGS[a] } else { Gpr::Rax };
            vec![Inst::Lea {
                width: Width::W64,
                dst,
                src: slot(0),
            }]
        }
        Shape::ArgFromRax => vec![Inst::MovRR {
            width: Width::W64,
            dst: ARG_REGS[a],
            src: if b == 0 { Gpr::Rax } else { ALL_REGS[b - 1] },
        }],
        Shape::RspStoreImm => vec![Inst::StoreI {
            width: Width::W64,
            dst: Mem::base(Gpr::Rsp, disp(2)),
            imm: IMM32_SENTINEL,
        }],
        Shape::ByValCopy => vec![
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::Rdi,
                src: Mem::base(Gpr::Rsp, disp(2)),
            },
            Inst::MovRI {
                width: Width::W32,
                dst: Gpr::Rcx,
                imm: i64::from(IMM32_SENTINEL),
            },
            Inst::RepMovsb,
        ],
        Shape::SetAl => {
            if a == 0 {
                vec![Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::Rax,
                    src: Gpr::Rax,
                }]
            } else {
                vec![Inst::MovRI {
                    width: Width::W32,
                    dst: Gpr::Rax,
                    imm: a as i64,
                }]
            }
        }
        Shape::CopySmall | Shape::SetSmall | Shape::SetZeroSmall => {
            let mut insts = vec![load_plain(Gpr::Rdi, 3, slot(0))];
            if shape == Shape::CopySmall {
                insts.push(load_plain(Gpr::Rsi, 3, slot(1)));
            } else if shape == Shape::SetZeroSmall {
                let len = 8 * a + b;
                if len >= 16 {
                    insts.push(Inst::Packed {
                        op: nanorust_x86_64::packed::PackedOp::Pxor,
                        dst: Xmm::new(0),
                        src: Xmm::new(0),
                    });
                }
                if len % 16 != 0 {
                    insts.push(Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W32,
                        dst: Gpr::Rax,
                        src: Gpr::Rax,
                    });
                }
            } else {
                insts.push(load_plain(Gpr::Rax, 0, slot(1)));
                insts.push(Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    imm: 0x0101_0101_0101_0101,
                });
                insts.push(Inst::ImulRR {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Gpr::Rdx,
                });
                if 8 * a + b >= 16 {
                    insts.push(Inst::MovToXmm {
                        width: Width::W64,
                        dst: Xmm::new(0),
                        src: Gpr::Rax,
                    });
                    insts.push(Inst::Packed {
                        op: nanorust_x86_64::packed::PackedOp::Punpcklqdq,
                        dst: Xmm::new(0),
                        src: Xmm::new(0),
                    });
                }
            }
            let len = 8 * a + b;
            let mut at = 0;
            while len - at >= 16 {
                if shape == Shape::CopySmall {
                    insts.push(Inst::LoadVector {
                        dst: Xmm::new(0),
                        src: Mem::base(Gpr::Rsi, at as i32),
                    });
                }
                insts.push(Inst::StoreVector {
                    dst: Mem::base(Gpr::Rdi, at as i32),
                    src: Xmm::new(0),
                });
                at += 16;
            }
            for (size, width) in [(8, Width::W64), (4, Width::W32), (2, Width::W16), (1, Width::W8)] {
                while len - at >= size {
                    if shape == Shape::CopySmall {
                        insts.push(match width {
                            Width::W8 => load_plain(Gpr::Rax, 0, Mem::base(Gpr::Rsi, at as i32)),
                            Width::W16 => load_plain(Gpr::Rax, 1, Mem::base(Gpr::Rsi, at as i32)),
                            _ => Inst::Load {
                                width,
                                dst: Gpr::Rax,
                                src: Mem::base(Gpr::Rsi, at as i32),
                            },
                        });
                    }
                    insts.push(Inst::Store {
                        width,
                        dst: Mem::base(Gpr::Rdi, at as i32),
                        src: Gpr::Rax,
                    });
                    at += size;
                }
            }
            insts
        }
        Shape::ZextRax => {
            let op = match b {
                0 => Inst::MovzxRR {
                    from: ExtendFrom::W8,
                    to: Width::W32,
                    dst: Gpr::Rax,
                    src: Gpr::Rax,
                },
                1 => Inst::MovzxRR {
                    from: ExtendFrom::W16,
                    to: Width::W32,
                    dst: Gpr::Rax,
                    src: Gpr::Rax,
                },
                _ => Inst::MovRR {
                    width: Width::W32,
                    dst: Gpr::Rax,
                    src: Gpr::Rax,
                },
            };
            vec![op, store(2, Gpr::Rax)]
        }
        Shape::SextRax => {
            let from = match b {
                0 => ExtendFrom::W8,
                1 => ExtendFrom::W16,
                _ => ExtendFrom::W32,
            };
            vec![
                Inst::MovsxRR {
                    from,
                    to: Width::W64,
                    dst: Gpr::Rax,
                    src: Gpr::Rax,
                },
                store(2, Gpr::Rax),
            ]
        }
        Shape::TestMem => vec![Inst::AluMI {
            op: AluOp::Cmp,
            width: w,
            dst: slot(0),
            imm: 0,
        }],
        Shape::RspStore => vec![Inst::Store {
            width: Width::W64,
            dst: Mem::base(Gpr::Rsp, disp(2)),
            src: Gpr::Rax,
        }],
        Shape::FloatLoad => vec![Inst::LoadScalar {
            precision: Precision::F64,
            dst: Xmm::new(a as u8),
            src: slot(0),
        }],
        Shape::FloatStore => vec![Inst::StoreScalar {
            precision: Precision::F64,
            dst: slot(2),
            src: Xmm::new(a as u8),
        }],
        Shape::Test => vec![
            load_plain(Gpr::Rax, 3, slot(0)),
            Inst::TestRR {
                width: w,
                dst: Gpr::Rax,
                src: Gpr::Rax,
            },
        ],
        Shape::CmpImm => vec![Inst::AluRI {
            op: AluOp::Cmp,
            width: Width::W64,
            dst: Gpr::Rax,
            imm: IMM32_SENTINEL,
        }],
        Shape::CmpImm64 => vec![
            Inst::MovRI {
                width: Width::W64,
                dst: Gpr::Rcx,
                imm: IMM64_SENTINEL,
            },
            Inst::AluRR {
                op: AluOp::Cmp,
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::Rcx,
            },
        ],
        Shape::UtoF64 | Shape::Fminmax | Shape::FloatToWideSat => unreachable!("encoded directly in encode"),
        Shape::ShuffleHalf | Shape::WideAtomicStore | Shape::WideAtomicRmw => unreachable!("encoded directly in encode"),
        Shape::VecLoad => vec![Inst::LoadVector {
            dst: Xmm::new(a as u8),
            src: slot(0),
        }],
        Shape::VecStore => vec![Inst::StoreVector {
            dst: slot(2),
            src: Xmm::new(a as u8),
        }],
        Shape::Vector => crate::stencil_vec::vector_insts(a, b),
        Shape::VectorShift => crate::stencil_vec::vector_shift_insts(a, b),
        Shape::VectorShiftImm => crate::stencil_vec::vector_shift_imm_insts(a, b, SHIFT_PROBES[0]),
        Shape::Splat => crate::stencil_vec::splat_insts(b),
        Shape::ExtractLane => crate::stencil_vec::extract_lane_insts(a, b),
        Shape::InsertLane => crate::stencil_vec::insert_lane_insts(a, b),
        Shape::Movemask => crate::stencil_vec::movemask_insts(b),
        Shape::X86Vec => crate::stencil_vec::x86_vec_insts(a),
        Shape::X86VecImm => crate::stencil_vec::x86_vec_imm_insts(a, SHIFT_PROBES[0]),
        Shape::X86Crc32 => crate::stencil_vec::x86_crc32_insts(b),
        Shape::WideAtomicLoad => crate::stencil_vec::wide_atomic_load_insts(),
        Shape::WideAtomicCas => crate::stencil_vec::wide_atomic_cas_insts(),
        Shape::FloatToIntSat => {
            let signed = (a >> 3) != 0;
            let src_prec = PRECISIONS[(a >> 2) & 1];
            let dst_w = a & 3;
            let mut insts = vec![Inst::LoadScalar {
                precision: src_prec,
                dst: Xmm::new(0),
                src: slot(0),
            }];
            if src_prec == Precision::F32 {
                insts.push(Inst::CvtFloatToFloat {
                    from: Precision::F32,
                    dst: Xmm::new(0),
                    src: Xmm::new(0),
                });
            }
            if dst_w < 3 {
                let bits = 8i32 << dst_w;
                let (low, high) = if signed {
                    (-(2f64.powi(bits - 1)), 2f64.powi(bits - 1) - 1.0)
                } else {
                    (0.0, 2f64.powi(bits) - 1.0)
                };
                insts.extend([
                    Inst::MovapsRR {
                        dst: Xmm::new(3),
                        src: Xmm::new(0),
                    },
                    Inst::MovRI {
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        imm: low.to_bits() as i64,
                    },
                    Inst::MovToXmm {
                        width: Width::W64,
                        dst: Xmm::new(1),
                        src: Gpr::Rcx,
                    },
                    Inst::MovRI {
                        width: Width::W64,
                        dst: Gpr::Rdx,
                        imm: high.to_bits() as i64,
                    },
                    Inst::MovToXmm {
                        width: Width::W64,
                        dst: Xmm::new(2),
                        src: Gpr::Rdx,
                    },
                    Inst::SseRR {
                        op: SseOp::Max,
                        precision: Precision::F64,
                        dst: Xmm::new(0),
                        src: Xmm::new(1),
                    },
                    Inst::SseRR {
                        op: SseOp::Min,
                        precision: Precision::F64,
                        dst: Xmm::new(0),
                        src: Xmm::new(2),
                    },
                    Inst::CvtFloatToInt {
                        width: Width::W64,
                        precision: Precision::F64,
                        dst: Gpr::Rax,
                        src: Xmm::new(0),
                    },
                    Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W32,
                        dst: Gpr::Rcx,
                        src: Gpr::Rcx,
                    },
                    Inst::Ucomi {
                        precision: Precision::F64,
                        left: Xmm::new(3),
                        right: Xmm::new(3),
                    },
                    Inst::CmovRR {
                        cond: Cond::P,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rcx,
                    },
                    store(2, Gpr::Rax),
                ]);
            } else if signed {
                insts.extend([
                    Inst::CvtFloatToInt {
                        width: Width::W64,
                        precision: Precision::F64,
                        dst: Gpr::Rax,
                        src: Xmm::new(0),
                    },
                    Inst::MovRI {
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        imm: 2f64.powi(63).to_bits() as i64,
                    },
                    Inst::MovToXmm {
                        width: Width::W64,
                        dst: Xmm::new(1),
                        src: Gpr::Rcx,
                    },
                    Inst::MovRI {
                        width: Width::W64,
                        dst: Gpr::Rdx,
                        imm: i64::MAX,
                    },
                    Inst::Ucomi {
                        precision: Precision::F64,
                        left: Xmm::new(0),
                        right: Xmm::new(1),
                    },
                    Inst::CmovRR {
                        cond: Cond::Ae,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rdx,
                    },
                    Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W32,
                        dst: Gpr::Rcx,
                        src: Gpr::Rcx,
                    },
                    Inst::Ucomi {
                        precision: Precision::F64,
                        left: Xmm::new(0),
                        right: Xmm::new(0),
                    },
                    Inst::CmovRR {
                        cond: Cond::P,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rcx,
                    },
                    store(2, Gpr::Rax),
                ]);
            } else {
                insts.extend([
                    Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W32,
                        dst: Gpr::Rcx,
                        src: Gpr::Rcx,
                    },
                    Inst::MovToXmm {
                        width: Width::W64,
                        dst: Xmm::new(1),
                        src: Gpr::Rcx,
                    },
                    Inst::SseRR {
                        op: SseOp::Max,
                        precision: Precision::F64,
                        dst: Xmm::new(0),
                        src: Xmm::new(1),
                    },
                    Inst::MovRI {
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        imm: 2f64.powi(63).to_bits() as i64,
                    },
                    Inst::MovToXmm {
                        width: Width::W64,
                        dst: Xmm::new(1),
                        src: Gpr::Rcx,
                    },
                    Inst::MovRI {
                        width: Width::W64,
                        dst: Gpr::Rdx,
                        imm: 2f64.powi(64).to_bits() as i64,
                    },
                    Inst::MovToXmm {
                        width: Width::W64,
                        dst: Xmm::new(2),
                        src: Gpr::Rdx,
                    },
                    Inst::MovapsRR {
                        dst: Xmm::new(3),
                        src: Xmm::new(0),
                    },
                    Inst::SseRR {
                        op: SseOp::Sub,
                        precision: Precision::F64,
                        dst: Xmm::new(3),
                        src: Xmm::new(1),
                    },
                    Inst::CvtFloatToInt {
                        width: Width::W64,
                        precision: Precision::F64,
                        dst: Gpr::Rcx,
                        src: Xmm::new(3),
                    },
                    Inst::MovRI {
                        width: Width::W64,
                        dst: Gpr::R8,
                        imm: i64::MIN,
                    },
                    Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        src: Gpr::R8,
                    },
                    Inst::CvtFloatToInt {
                        width: Width::W64,
                        precision: Precision::F64,
                        dst: Gpr::Rax,
                        src: Xmm::new(0),
                    },
                    Inst::Ucomi {
                        precision: Precision::F64,
                        left: Xmm::new(0),
                        right: Xmm::new(1),
                    },
                    Inst::CmovRR {
                        cond: Cond::Ae,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rcx,
                    },
                    Inst::MovRI {
                        width: Width::W64,
                        dst: Gpr::Rdx,
                        imm: -1,
                    },
                    Inst::Ucomi {
                        precision: Precision::F64,
                        left: Xmm::new(0),
                        right: Xmm::new(2),
                    },
                    Inst::CmovRR {
                        cond: Cond::Ae,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rdx,
                    },
                    store(2, Gpr::Rax),
                ]);
            }
            insts
        }
        Shape::Bitrev => {
            let mut insts = vec![load_plain(Gpr::Rax, b, slot(0))];
            emit_bitrev64(&mut insts, Gpr::Rax);
            let bits = 8u8 << b;
            if bits < 64 {
                insts.push(Inst::ShiftRI {
                    op: ShiftOp::Shr,
                    width: Width::W64,
                    dst: Gpr::Rax,
                    amount: 64 - bits,
                });
            }
            insts.push(store(2, Gpr::Rax));
            insts
        }
        Shape::Sext128 => {
            let load = if b < 3 {
                load_signed(Gpr::Rax, b, slot(0))
            } else {
                load_plain(Gpr::Rax, 3, slot(0))
            };
            vec![
                load,
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R10,
                    src: slot(2),
                },
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 0),
                    src: Gpr::Rax,
                },
                Inst::ShiftRI {
                    op: ShiftOp::Sar,
                    width: Width::W64,
                    dst: Gpr::Rax,
                    amount: 63,
                },
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 8),
                    src: Gpr::Rax,
                },
            ]
        }
        Shape::WideAddSub => {
            let (lo_op, hi_op) = if a == 0 {
                (AluOp::Add, AluOp::Adc)
            } else {
                (AluOp::Sub, AluOp::Sbb)
            };
            vec![
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R8,
                    src: slot(0),
                },
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R9,
                    src: slot(1),
                },
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R10,
                    src: slot(2),
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Mem::base(Gpr::R8, 0),
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    src: Mem::base(Gpr::R8, 8),
                },
                Inst::AluRM {
                    op: lo_op,
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Mem::base(Gpr::R9, 0),
                },
                Inst::AluRM {
                    op: hi_op,
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    src: Mem::base(Gpr::R9, 8),
                },
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 0),
                    src: Gpr::Rax,
                },
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 8),
                    src: Gpr::Rdx,
                },
            ]
        }
        Shape::WideMul => vec![
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::R8,
                src: slot(0),
            },
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::R9,
                src: slot(1),
            },
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::R10,
                src: slot(2),
            },
            Inst::Load {
                width: Width::W64,
                dst: Gpr::Rax,
                src: Mem::base(Gpr::R8, 0),
            },
            Inst::Load {
                width: Width::W64,
                dst: Gpr::R11,
                src: Mem::base(Gpr::R9, 0),
            },
            Inst::Unary {
                op: UnaryOp::Mul,
                width: Width::W64,
                dst: Gpr::R11,
            },
            Inst::Load {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Mem::base(Gpr::R8, 8),
            },
            Inst::ImulRM {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Mem::base(Gpr::R9, 0),
            },
            Inst::AluRR {
                op: AluOp::Add,
                width: Width::W64,
                dst: Gpr::Rdx,
                src: Gpr::Rcx,
            },
            Inst::Load {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Mem::base(Gpr::R8, 0),
            },
            Inst::ImulRM {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Mem::base(Gpr::R9, 8),
            },
            Inst::AluRR {
                op: AluOp::Add,
                width: Width::W64,
                dst: Gpr::Rdx,
                src: Gpr::Rcx,
            },
            Inst::Store {
                width: Width::W64,
                dst: Mem::base(Gpr::R10, 0),
                src: Gpr::Rax,
            },
            Inst::Store {
                width: Width::W64,
                dst: Mem::base(Gpr::R10, 8),
                src: Gpr::Rdx,
            },
        ],
        Shape::WideShift => {
            let mut insts = vec![
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R8,
                    src: slot(0),
                },
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R10,
                    src: slot(2),
                },
                load_plain(Gpr::Rcx, 0, slot(3)),
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Mem::base(Gpr::R8, 0),
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    src: Mem::base(Gpr::R8, 8),
                },
            ];
            match a {
                0 => {
                    insts.extend([
                        Inst::DoubleShiftRCl {
                            op: DoubleShiftOp::Shld,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::Rax,
                        },
                        Inst::ShiftRCl {
                            op: ShiftOp::Shl,
                            width: Width::W64,
                            dst: Gpr::Rax,
                        },
                        Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W32,
                            dst: Gpr::R9,
                            src: Gpr::R9,
                        },
                        Inst::TestRI {
                            width: Width::W8,
                            dst: Gpr::Rcx,
                            imm: 64,
                        },
                        Inst::CmovRR {
                            cond: Cond::Ne,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::Rax,
                        },
                        Inst::CmovRR {
                            cond: Cond::Ne,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::R9,
                        },
                    ]);
                }
                1 | 2 => {
                    let shift = if a == 2 { ShiftOp::Sar } else { ShiftOp::Shr };
                    if a == 2 {
                        insts.extend([
                            Inst::MovRR {
                                width: Width::W64,
                                dst: Gpr::R9,
                                src: Gpr::Rdx,
                            },
                            Inst::ShiftRI {
                                op: ShiftOp::Sar,
                                width: Width::W64,
                                dst: Gpr::R9,
                                amount: 63,
                            },
                        ]);
                    } else {
                        insts.push(Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W32,
                            dst: Gpr::R9,
                            src: Gpr::R9,
                        });
                    }
                    insts.extend([
                        Inst::DoubleShiftRCl {
                            op: DoubleShiftOp::Shrd,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rdx,
                        },
                        Inst::ShiftRCl {
                            op: shift,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                        },
                        Inst::TestRI {
                            width: Width::W8,
                            dst: Gpr::Rcx,
                            imm: 64,
                        },
                        Inst::CmovRR {
                            cond: Cond::Ne,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rdx,
                        },
                        Inst::CmovRR {
                            cond: Cond::Ne,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::R9,
                        },
                    ]);
                }
                3 => {
                    insts.extend([
                        Inst::MovRR {
                            width: Width::W64,
                            dst: Gpr::R9,
                            src: Gpr::Rax,
                        },
                        Inst::MovRR {
                            width: Width::W64,
                            dst: Gpr::R11,
                            src: Gpr::Rdx,
                        },
                        Inst::DoubleShiftRCl {
                            op: DoubleShiftOp::Shld,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::Rax,
                        },
                        Inst::DoubleShiftRCl {
                            op: DoubleShiftOp::Shld,
                            width: Width::W64,
                            dst: Gpr::R9,
                            src: Gpr::R11,
                        },
                        Inst::MovRR {
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::R9,
                        },
                        Inst::TestRI {
                            width: Width::W8,
                            dst: Gpr::Rcx,
                            imm: 64,
                        },
                        Inst::MovRR {
                            width: Width::W64,
                            dst: Gpr::R9,
                            src: Gpr::Rax,
                        },
                        Inst::CmovRR {
                            cond: Cond::Ne,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rdx,
                        },
                        Inst::CmovRR {
                            cond: Cond::Ne,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::R9,
                        },
                    ]);
                }
                _ => {
                    insts.extend([
                        Inst::MovRR {
                            width: Width::W64,
                            dst: Gpr::R9,
                            src: Gpr::Rax,
                        },
                        Inst::MovRR {
                            width: Width::W64,
                            dst: Gpr::R11,
                            src: Gpr::Rdx,
                        },
                        Inst::DoubleShiftRCl {
                            op: DoubleShiftOp::Shrd,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rdx,
                        },
                        Inst::DoubleShiftRCl {
                            op: DoubleShiftOp::Shrd,
                            width: Width::W64,
                            dst: Gpr::R11,
                            src: Gpr::R9,
                        },
                        Inst::MovRR {
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::R11,
                        },
                        Inst::TestRI {
                            width: Width::W8,
                            dst: Gpr::Rcx,
                            imm: 64,
                        },
                        Inst::MovRR {
                            width: Width::W64,
                            dst: Gpr::R9,
                            src: Gpr::Rax,
                        },
                        Inst::CmovRR {
                            cond: Cond::Ne,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rdx,
                        },
                        Inst::CmovRR {
                            cond: Cond::Ne,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::R9,
                        },
                    ]);
                }
            }
            insts.extend([
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 0),
                    src: Gpr::Rax,
                },
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 8),
                    src: Gpr::Rdx,
                },
            ]);
            insts
        }
        Shape::WideOverflow => {
            if a >= 4 {
                let signed = a == 5;
                let mut insts = vec![
                    Inst::Lea {
                        width: Width::W64,
                        dst: Gpr::R8,
                        src: slot(0),
                    },
                    Inst::Lea {
                        width: Width::W64,
                        dst: Gpr::R9,
                        src: slot(1),
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Mem::base(Gpr::R8, 0),
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        src: Mem::base(Gpr::R9, 0),
                    },
                    Inst::Unary {
                        op: UnaryOp::Mul,
                        width: Width::W64,
                        dst: Gpr::Rcx,
                    },
                    Inst::MovToXmm {
                        width: Width::W64,
                        dst: Xmm::new(0),
                        src: Gpr::Rax,
                    },
                    Inst::MovRR {
                        width: Width::W64,
                        dst: Gpr::R11,
                        src: Gpr::Rdx,
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Mem::base(Gpr::R8, 0),
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        src: Mem::base(Gpr::R9, 8),
                    },
                    Inst::Unary {
                        op: UnaryOp::Mul,
                        width: Width::W64,
                        dst: Gpr::Rcx,
                    },
                    Inst::AluRR {
                        op: AluOp::Add,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::R11,
                    },
                    Inst::AluRI {
                        op: AluOp::Adc,
                        width: Width::W64,
                        dst: Gpr::Rdx,
                        imm: 0,
                    },
                    Inst::MovRR {
                        width: Width::W64,
                        dst: Gpr::Rsi,
                        src: Gpr::Rax,
                    },
                    Inst::MovRR {
                        width: Width::W64,
                        dst: Gpr::Rdi,
                        src: Gpr::Rdx,
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Mem::base(Gpr::R8, 8),
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        src: Mem::base(Gpr::R9, 0),
                    },
                    Inst::Unary {
                        op: UnaryOp::Mul,
                        width: Width::W64,
                        dst: Gpr::Rcx,
                    },
                    Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W32,
                        dst: Gpr::R11,
                        src: Gpr::R11,
                    },
                    Inst::AluRR {
                        op: AluOp::Add,
                        width: Width::W64,
                        dst: Gpr::Rsi,
                        src: Gpr::Rax,
                    },
                    Inst::AluRR {
                        op: AluOp::Adc,
                        width: Width::W64,
                        dst: Gpr::Rdi,
                        src: Gpr::Rdx,
                    },
                    Inst::AluRI {
                        op: AluOp::Adc,
                        width: Width::W64,
                        dst: Gpr::R11,
                        imm: 0,
                    },
                    Inst::MovToXmm {
                        width: Width::W64,
                        dst: Xmm::new(1),
                        src: Gpr::Rsi,
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Mem::base(Gpr::R8, 8),
                    },
                    Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rcx,
                        src: Mem::base(Gpr::R9, 8),
                    },
                    Inst::Unary {
                        op: UnaryOp::Mul,
                        width: Width::W64,
                        dst: Gpr::Rcx,
                    },
                    Inst::AluRR {
                        op: AluOp::Add,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rdi,
                    },
                    Inst::AluRR {
                        op: AluOp::Adc,
                        width: Width::W64,
                        dst: Gpr::Rdx,
                        src: Gpr::R11,
                    },
                ];
                if signed {
                    insts.extend([
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rcx,
                            src: Mem::base(Gpr::R8, 8),
                        },
                        Inst::ShiftRI {
                            op: ShiftOp::Sar,
                            width: Width::W64,
                            dst: Gpr::Rcx,
                            amount: 63,
                        },
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rsi,
                            src: Mem::base(Gpr::R9, 0),
                        },
                        Inst::AluRR {
                            op: AluOp::And,
                            width: Width::W64,
                            dst: Gpr::Rsi,
                            src: Gpr::Rcx,
                        },
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rdi,
                            src: Mem::base(Gpr::R9, 8),
                        },
                        Inst::AluRR {
                            op: AluOp::And,
                            width: Width::W64,
                            dst: Gpr::Rdi,
                            src: Gpr::Rcx,
                        },
                        Inst::AluRR {
                            op: AluOp::Sub,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rsi,
                        },
                        Inst::AluRR {
                            op: AluOp::Sbb,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::Rdi,
                        },
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rcx,
                            src: Mem::base(Gpr::R9, 8),
                        },
                        Inst::ShiftRI {
                            op: ShiftOp::Sar,
                            width: Width::W64,
                            dst: Gpr::Rcx,
                            amount: 63,
                        },
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rsi,
                            src: Mem::base(Gpr::R8, 0),
                        },
                        Inst::AluRR {
                            op: AluOp::And,
                            width: Width::W64,
                            dst: Gpr::Rsi,
                            src: Gpr::Rcx,
                        },
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rdi,
                            src: Mem::base(Gpr::R8, 8),
                        },
                        Inst::AluRR {
                            op: AluOp::And,
                            width: Width::W64,
                            dst: Gpr::Rdi,
                            src: Gpr::Rcx,
                        },
                        Inst::AluRR {
                            op: AluOp::Sub,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rsi,
                        },
                        Inst::AluRR {
                            op: AluOp::Sbb,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::Rdi,
                        },
                        Inst::MovFromXmm {
                            width: Width::W64,
                            dst: Gpr::Rcx,
                            src: Xmm::new(1),
                        },
                        Inst::ShiftRI {
                            op: ShiftOp::Sar,
                            width: Width::W64,
                            dst: Gpr::Rcx,
                            amount: 63,
                        },
                        Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rcx,
                        },
                        Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::Rcx,
                        },
                    ]);
                }
                insts.extend([
                    Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W32,
                        dst: Gpr::Rcx,
                        src: Gpr::Rcx,
                    },
                    Inst::AluRR {
                        op: AluOp::Or,
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Gpr::Rdx,
                    },
                    Inst::Setcc {
                        cond: Cond::Ne,
                        dst: Gpr::Rcx,
                    },
                    Inst::Lea {
                        width: Width::W64,
                        dst: Gpr::R10,
                        src: slot(2),
                    },
                    Inst::StoreScalar {
                        precision: Precision::F64,
                        dst: Mem::base(Gpr::R10, 0),
                        src: Xmm::new(0),
                    },
                    Inst::StoreScalar {
                        precision: Precision::F64,
                        dst: Mem::base(Gpr::R10, 8),
                        src: Xmm::new(1),
                    },
                    store(3, Gpr::Rcx),
                ]);
                return insts;
            }
            let (lo_op, hi_op, cond) = match a {
                0 => (AluOp::Add, AluOp::Adc, Cond::B),
                1 => (AluOp::Add, AluOp::Adc, Cond::O),
                2 => (AluOp::Sub, AluOp::Sbb, Cond::B),
                _ => (AluOp::Sub, AluOp::Sbb, Cond::O),
            };
            vec![
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R8,
                    src: slot(0),
                },
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R9,
                    src: slot(1),
                },
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R10,
                    src: slot(2),
                },
                Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::Rcx,
                    src: Gpr::Rcx,
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Mem::base(Gpr::R8, 0),
                },
                Inst::Load {
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    src: Mem::base(Gpr::R8, 8),
                },
                Inst::AluRM {
                    op: lo_op,
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Mem::base(Gpr::R9, 0),
                },
                Inst::AluRM {
                    op: hi_op,
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    src: Mem::base(Gpr::R9, 8),
                },
                Inst::Setcc { cond, dst: Gpr::Rcx },
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 0),
                    src: Gpr::Rax,
                },
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 8),
                    src: Gpr::Rdx,
                },
                store(3, Gpr::Rcx),
            ]
        }
        Shape::WideIcmp => {
            let mut insts = vec![
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R8,
                    src: slot(0),
                },
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R9,
                    src: slot(1),
                },
                Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::Rcx,
                    src: Gpr::Rcx,
                },
            ];
            match a {
                0 | 1 => {
                    insts.extend([
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Mem::base(Gpr::R8, 0),
                        },
                        Inst::AluRM {
                            op: AluOp::Xor,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Mem::base(Gpr::R9, 0),
                        },
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Mem::base(Gpr::R8, 8),
                        },
                        Inst::AluRM {
                            op: AluOp::Xor,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Mem::base(Gpr::R9, 8),
                        },
                        Inst::AluRR {
                            op: AluOp::Or,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rdx,
                        },
                        Inst::Setcc {
                            cond: if a == 0 { Cond::E } else { Cond::Ne },
                            dst: Gpr::Rcx,
                        },
                    ]);
                }
                _ => {
                    let cond = match a {
                        2 => Cond::L,
                        3 => Cond::Ge,
                        4 => Cond::B,
                        _ => Cond::Ae,
                    };
                    insts.extend([
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Mem::base(Gpr::R8, 0),
                        },
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Mem::base(Gpr::R8, 8),
                        },
                        Inst::AluRM {
                            op: AluOp::Cmp,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Mem::base(Gpr::R9, 0),
                        },
                        Inst::AluRM {
                            op: AluOp::Sbb,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Mem::base(Gpr::R9, 8),
                        },
                        Inst::Setcc { cond, dst: Gpr::Rcx },
                    ]);
                }
            }
            insts.push(store(2, Gpr::Rcx));
            insts
        }
        Shape::WideSelect => vec![
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::R8,
                src: slot(0),
            },
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::R9,
                src: slot(1),
            },
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::R10,
                src: slot(2),
            },
            load_plain(Gpr::Rcx, b, slot(3)),
            Inst::Load {
                width: Width::W64,
                dst: Gpr::Rax,
                src: Mem::base(Gpr::R9, 0),
            },
            Inst::Load {
                width: Width::W64,
                dst: Gpr::Rdx,
                src: Mem::base(Gpr::R9, 8),
            },
            Inst::Load {
                width: Width::W64,
                dst: Gpr::Rsi,
                src: Mem::base(Gpr::R8, 0),
            },
            Inst::Load {
                width: Width::W64,
                dst: Gpr::Rdi,
                src: Mem::base(Gpr::R8, 8),
            },
            Inst::TestRR {
                width: w,
                dst: Gpr::Rcx,
                src: Gpr::Rcx,
            },
            Inst::CmovRR {
                cond: Cond::Ne,
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::Rsi,
            },
            Inst::CmovRR {
                cond: Cond::Ne,
                width: Width::W64,
                dst: Gpr::Rdx,
                src: Gpr::Rdi,
            },
            Inst::Store {
                width: Width::W64,
                dst: Mem::base(Gpr::R10, 0),
                src: Gpr::Rax,
            },
            Inst::Store {
                width: Width::W64,
                dst: Mem::base(Gpr::R10, 8),
                src: Gpr::Rdx,
            },
        ],
        Shape::WideUnary => {
            let mut insts = vec![
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R8,
                    src: slot(0),
                },
                Inst::Lea {
                    width: Width::W64,
                    dst: Gpr::R10,
                    src: slot(2),
                },
            ];
            match a {
                0 => {
                    insts.extend([
                        Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W32,
                            dst: Gpr::Rax,
                            src: Gpr::Rax,
                        },
                        Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W32,
                            dst: Gpr::Rdx,
                            src: Gpr::Rdx,
                        },
                        Inst::AluRM {
                            op: AluOp::Sub,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Mem::base(Gpr::R8, 0),
                        },
                        Inst::AluRM {
                            op: AluOp::Sbb,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Mem::base(Gpr::R8, 8),
                        },
                    ]);
                }
                1 => {
                    insts.extend([
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Mem::base(Gpr::R8, 0),
                        },
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Mem::base(Gpr::R8, 8),
                        },
                        Inst::Unary {
                            op: UnaryOp::Not,
                            width: Width::W64,
                            dst: Gpr::Rax,
                        },
                        Inst::Unary {
                            op: UnaryOp::Not,
                            width: Width::W64,
                            dst: Gpr::Rdx,
                        },
                    ]);
                }
                2 => {
                    insts.extend([
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Mem::base(Gpr::R8, 8),
                        },
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Mem::base(Gpr::R8, 0),
                        },
                        Inst::Bswap {
                            width: Width::W64,
                            dst: Gpr::Rax,
                        },
                        Inst::Bswap {
                            width: Width::W64,
                            dst: Gpr::Rdx,
                        },
                    ]);
                }
                3 => {
                    insts.extend([
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::R9,
                            src: Mem::base(Gpr::R8, 8),
                        },
                        Inst::BitCount {
                            op: BitCountOp::Bsr,
                            width: Width::W64,
                            dst: Gpr::Rcx,
                            src: Gpr::R9,
                        },
                        Inst::AluRI {
                            op: AluOp::Xor,
                            width: Width::W64,
                            dst: Gpr::Rcx,
                            imm: 63,
                        },
                        Inst::MovRI {
                            width: Width::W64,
                            dst: Gpr::R11,
                            imm: 64,
                        },
                        Inst::TestRR {
                            width: Width::W64,
                            dst: Gpr::R9,
                            src: Gpr::R9,
                        },
                        Inst::CmovRR {
                            cond: Cond::E,
                            width: Width::W64,
                            dst: Gpr::Rcx,
                            src: Gpr::R11,
                        },
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Mem::base(Gpr::R8, 0),
                        },
                        Inst::BitCount {
                            op: BitCountOp::Bsr,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rdx,
                        },
                        Inst::AluRI {
                            op: AluOp::Xor,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            imm: 63,
                        },
                        Inst::TestRR {
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::Rdx,
                        },
                        Inst::CmovRR {
                            cond: Cond::E,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::R11,
                        },
                        Inst::AluRI {
                            op: AluOp::Add,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            imm: 64,
                        },
                        Inst::TestRR {
                            width: Width::W64,
                            dst: Gpr::R9,
                            src: Gpr::R9,
                        },
                        Inst::CmovRR {
                            cond: Cond::Ne,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rcx,
                        },
                        Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W32,
                            dst: Gpr::Rdx,
                            src: Gpr::Rdx,
                        },
                    ]);
                }
                4 => {
                    insts.extend([
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::R9,
                            src: Mem::base(Gpr::R8, 0),
                        },
                        Inst::BitCount {
                            op: BitCountOp::Bsf,
                            width: Width::W64,
                            dst: Gpr::Rcx,
                            src: Gpr::R9,
                        },
                        Inst::MovRI {
                            width: Width::W64,
                            dst: Gpr::R11,
                            imm: 64,
                        },
                        Inst::TestRR {
                            width: Width::W64,
                            dst: Gpr::R9,
                            src: Gpr::R9,
                        },
                        Inst::CmovRR {
                            cond: Cond::E,
                            width: Width::W64,
                            dst: Gpr::Rcx,
                            src: Gpr::R11,
                        },
                        Inst::Load {
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Mem::base(Gpr::R8, 8),
                        },
                        Inst::BitCount {
                            op: BitCountOp::Bsf,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rdx,
                        },
                        Inst::TestRR {
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::Rdx,
                        },
                        Inst::CmovRR {
                            cond: Cond::E,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::R11,
                        },
                        Inst::AluRI {
                            op: AluOp::Add,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            imm: 64,
                        },
                        Inst::TestRR {
                            width: Width::W64,
                            dst: Gpr::R9,
                            src: Gpr::R9,
                        },
                        Inst::CmovRR {
                            cond: Cond::Ne,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::Rcx,
                        },
                        Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W32,
                            dst: Gpr::Rdx,
                            src: Gpr::Rdx,
                        },
                    ]);
                }
                5 => {
                    insts.push(Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Mem::base(Gpr::R8, 0),
                    });
                    emit_popcnt64(&mut insts, Gpr::Rax);
                    insts.push(Inst::MovRR {
                        width: Width::W64,
                        dst: Gpr::R9,
                        src: Gpr::Rax,
                    });
                    insts.push(Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Mem::base(Gpr::R8, 8),
                    });
                    emit_popcnt64(&mut insts, Gpr::Rax);
                    insts.extend([
                        Inst::AluRR {
                            op: AluOp::Add,
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::R9,
                        },
                        Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W32,
                            dst: Gpr::Rdx,
                            src: Gpr::Rdx,
                        },
                    ]);
                }
                _ => {
                    insts.push(Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Mem::base(Gpr::R8, 8),
                    });
                    emit_bitrev64(&mut insts, Gpr::Rax);
                    insts.push(Inst::MovRR {
                        width: Width::W64,
                        dst: Gpr::R9,
                        src: Gpr::Rax,
                    });
                    insts.push(Inst::Load {
                        width: Width::W64,
                        dst: Gpr::Rax,
                        src: Mem::base(Gpr::R8, 0),
                    });
                    emit_bitrev64(&mut insts, Gpr::Rax);
                    insts.extend([
                        Inst::MovRR {
                            width: Width::W64,
                            dst: Gpr::Rdx,
                            src: Gpr::Rax,
                        },
                        Inst::MovRR {
                            width: Width::W64,
                            dst: Gpr::Rax,
                            src: Gpr::R9,
                        },
                    ]);
                }
            }
            insts.extend([
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 0),
                    src: Gpr::Rax,
                },
                Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, 8),
                    src: Gpr::Rdx,
                },
            ]);
            insts
        }
    }
}

fn emit_bitrev64(insts: &mut Vec<Inst>, reg: Gpr) {
    let steps: [(u8, i64); 3] = [(1, 0x5555_5555_5555_5555), (2, 0x3333_3333_3333_3333), (4, 0x0f0f_0f0f_0f0f_0f0f)];
    for (shift, mask) in steps {
        insts.extend([
            Inst::MovRI {
                width: Width::W64,
                dst: Gpr::Rdx,
                imm: mask,
            },
            Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: reg,
            },
            Inst::ShiftRI {
                op: ShiftOp::Shr,
                width: Width::W64,
                dst: Gpr::Rcx,
                amount: shift,
            },
            Inst::AluRR {
                op: AluOp::And,
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::Rdx,
            },
            Inst::AluRR {
                op: AluOp::And,
                width: Width::W64,
                dst: reg,
                src: Gpr::Rdx,
            },
            Inst::ShiftRI {
                op: ShiftOp::Shl,
                width: Width::W64,
                dst: reg,
                amount: shift,
            },
            Inst::AluRR {
                op: AluOp::Or,
                width: Width::W64,
                dst: reg,
                src: Gpr::Rcx,
            },
        ]);
    }
    insts.push(Inst::Bswap {
        width: Width::W64,
        dst: reg,
    });
}

fn emit_popcnt64(insts: &mut Vec<Inst>, reg: Gpr) {
    insts.extend([
        Inst::MovRR {
            width: Width::W64,
            dst: Gpr::Rcx,
            src: reg,
        },
        Inst::ShiftRI {
            op: ShiftOp::Shr,
            width: Width::W64,
            dst: Gpr::Rcx,
            amount: 1,
        },
        Inst::MovRI {
            width: Width::W64,
            dst: Gpr::Rdx,
            imm: 0x5555_5555_5555_5555,
        },
        Inst::AluRR {
            op: AluOp::And,
            width: Width::W64,
            dst: Gpr::Rcx,
            src: Gpr::Rdx,
        },
        Inst::AluRR {
            op: AluOp::Sub,
            width: Width::W64,
            dst: reg,
            src: Gpr::Rcx,
        },
        Inst::MovRR {
            width: Width::W64,
            dst: Gpr::Rcx,
            src: reg,
        },
        Inst::ShiftRI {
            op: ShiftOp::Shr,
            width: Width::W64,
            dst: Gpr::Rcx,
            amount: 2,
        },
        Inst::MovRI {
            width: Width::W64,
            dst: Gpr::Rdx,
            imm: 0x3333_3333_3333_3333,
        },
        Inst::AluRR {
            op: AluOp::And,
            width: Width::W64,
            dst: reg,
            src: Gpr::Rdx,
        },
        Inst::AluRR {
            op: AluOp::And,
            width: Width::W64,
            dst: Gpr::Rcx,
            src: Gpr::Rdx,
        },
        Inst::AluRR {
            op: AluOp::Add,
            width: Width::W64,
            dst: reg,
            src: Gpr::Rcx,
        },
        Inst::MovRR {
            width: Width::W64,
            dst: Gpr::Rcx,
            src: reg,
        },
        Inst::ShiftRI {
            op: ShiftOp::Shr,
            width: Width::W64,
            dst: Gpr::Rcx,
            amount: 4,
        },
        Inst::AluRR {
            op: AluOp::Add,
            width: Width::W64,
            dst: reg,
            src: Gpr::Rcx,
        },
        Inst::MovRI {
            width: Width::W64,
            dst: Gpr::Rdx,
            imm: 0x0f0f_0f0f_0f0f_0f0f,
        },
        Inst::AluRR {
            op: AluOp::And,
            width: Width::W64,
            dst: reg,
            src: Gpr::Rdx,
        },
        Inst::MovRI {
            width: Width::W64,
            dst: Gpr::Rdx,
            imm: 0x0101_0101_0101_0101,
        },
        Inst::ImulRR {
            width: Width::W64,
            dst: reg,
            src: Gpr::Rdx,
        },
        Inst::ShiftRI {
            op: ShiftOp::Shr,
            width: Width::W64,
            dst: reg,
            amount: 56,
        },
    ]);
}

fn slot_rcx() -> Mem {
    Mem::base(Gpr::Rcx, disp(3))
}

const INDEX_INITIAL_CAP: usize = 512;

struct KeyIndex {
    entries: Vec<(u32, u32)>,
    mask: usize,
    len: usize,
}

impl KeyIndex {
    fn new() -> KeyIndex {
        KeyIndex {
            entries: vec![(NONE, NONE); INDEX_INITIAL_CAP],
            mask: INDEX_INITIAL_CAP - 1,
            len: 0,
        }
    }

    #[inline]
    fn slot(&self, key: u32) -> usize {
        let mut at = (key.wrapping_mul(0x9e37_79b9) as usize) & self.mask;
        loop {
            let k = self.entries[at].0;
            if k == key || k == NONE {
                return at;
            }
            at = (at + 1) & self.mask;
        }
    }

    #[inline]
    fn get(&self, key: u32) -> u32 {
        let at = self.slot(key);
        if self.entries[at].0 == key { self.entries[at].1 } else { NONE }
    }

    fn insert(&mut self, key: u32, val: u32) {
        if (self.len + 1) * 2 >= self.entries.len() {
            let cap = self.entries.len() * 2;
            let old = std::mem::replace(&mut self.entries, vec![(NONE, NONE); cap]);
            self.mask = cap - 1;
            self.len = 0;
            for (k, v) in old {
                if k != NONE {
                    let at = self.slot(k);
                    self.entries[at] = (k, v);
                    self.len += 1;
                }
            }
        }
        let at = self.slot(key);
        if self.entries[at].0 == NONE {
            self.len += 1;
        }
        self.entries[at] = (key, val);
    }
}

pub struct Table {
    pub bytes: Vec<u8>,
    pub holes: Vec<Hole>,
    pub stencils: Vec<Stencil>,
    index: KeyIndex,
    encoder: Encoder,
    probe_encoder: Encoder,
    disp_holes: Vec<Hole>,
    frame: Gpr,
}

impl Default for Table {
    fn default() -> Self {
        Table::new()
    }
}

impl Table {
    pub fn new() -> Table {
        Table {
            bytes: Vec::with_capacity(4096),
            holes: Vec::with_capacity(512),
            stencils: Vec::with_capacity(256),
            index: KeyIndex::new(),
            encoder: Encoder::new(),
            probe_encoder: Encoder::new(),
            disp_holes: Vec::new(),
            frame: Gpr::Rbp,
        }
    }

    pub fn get(&mut self, shape: Shape, a: usize, b: usize, variant: usize) -> Stencil {
        let key = key(shape, a, b, variant) as u32;
        let id = self.index.get(key);
        if id != NONE {
            return self.stencils[id as usize];
        }
        let stencil = if variant & DISP8 != 0 {
            self.narrow(shape, a, b, variant & !DISP8)
        } else {
            self.build(shape, a, b, variant)
        };
        self.index.insert(key, self.stencils.len() as u32);
        self.stencils.push(stencil);
        stencil
    }

    fn narrow(&mut self, shape: Shape, a: usize, b: usize, variant: usize) -> Stencil {
        let wide = self.get(shape, a, b, variant);
        let wide_holes = &self.holes[wide.holes_start as usize..wide.holes_start as usize + wide.holes_len as usize];
        let mut wanted = [0usize; 4];
        for hole in wide_holes {
            if let HoleKind::Disp(k) = hole.kind {
                wanted[k as usize] += 1;
            }
        }
        let holes_wide: usize = wanted.iter().sum();
        if holes_wide == 0 {
            return wide;
        }
        let bytes_mark = self.bytes.len();
        let holes_mark = self.holes.len();
        DISPS.with(|disps| disps.set(DISP8_SENTINELS[1]));
        let other = self.build(shape, a, b, variant);
        DISPS.with(|disps| disps.set(DISP8_SENTINELS[0]));
        let narrow = self.build(shape, a, b, variant);
        DISPS.with(|disps| disps.set(DISP_SENTINELS));
        let other_code = other.start as usize..other.start as usize + other.len as usize;
        let narrow_code = narrow.start as usize..narrow.start as usize + narrow.len as usize;
        let mut found = [0usize; 4];
        self.disp_holes.clear();
        let mut viable = narrow.len == other.len && narrow.len as usize + 3 * holes_wide == wide.len as usize;
        if viable {
            for (at, (x, y)) in self.bytes[narrow_code].iter().zip(&self.bytes[other_code]).enumerate() {
                if x == y {
                    continue;
                }
                match (0..4).find(|&k| i32::from(*x) == DISP8_SENTINELS[0][k] && i32::from(*y) == DISP8_SENTINELS[1][k]) {
                    Some(k) => {
                        found[k] += 1;
                        self.disp_holes.push(Hole {
                            at: at as u16,
                            kind: HoleKind::Disp8(k as u8),
                        });
                    }
                    None => viable = false,
                }
            }
        }
        if !viable || found != wanted {
            self.bytes.truncate(bytes_mark);
            self.holes.truncate(holes_mark);
            return wide;
        }
        let narrow_start = narrow.start as usize;
        let narrow_len = narrow.len as usize;
        self.bytes.copy_within(narrow_start..narrow_start + narrow_len, bytes_mark);
        self.bytes.truncate(bytes_mark + narrow_len);
        let nh_start = narrow.holes_start as usize;
        let nh_len = narrow.holes_len as usize;
        self.holes.copy_within(nh_start..nh_start + nh_len, holes_mark);
        self.holes.truncate(holes_mark + nh_len);
        let start = bytes_mark as u32;
        let holes_start = holes_mark as u32;
        self.holes.extend_from_slice(&self.disp_holes);
        Stencil {
            start,
            len: narrow.len,
            holes_start,
            holes_len: (self.holes.len() as u32 - holes_start) as u16,
        }
    }

    pub fn leaf() -> Table {
        Table {
            frame: Gpr::Rsp,
            ..Table::new()
        }
    }

    fn build(&mut self, shape: Shape, a: usize, b: usize, variant: usize) -> Stencil {
        BASE.with(|base| base.set(self.frame));
        let stencil = self.encode(shape, a, b, variant);
        BASE.with(|base| base.set(Gpr::Rbp));
        stencil
    }

    fn encode(&mut self, shape: Shape, a: usize, b: usize, variant: usize) -> Stencil {
        self.encoder.clear();
        if shape == Shape::Fminmax {
            let precision = PRECISIONS[b];
            let op = if a == 1 { SseOp::Max } else { SseOp::Min };
            let done = self.encoder.label();
            self.encoder.emit(&Inst::LoadScalar {
                precision,
                dst: Xmm::new(0),
                src: slot(0),
            });
            self.encoder.emit(&Inst::LoadScalar {
                precision,
                dst: Xmm::new(1),
                src: slot(1),
            });
            self.encoder.emit(&Inst::Ucomi {
                precision,
                left: Xmm::new(1),
                right: Xmm::new(1),
            });
            self.encoder.emit(&Inst::Jcc {
                cond: Cond::P,
                target: done,
            });
            self.encoder.emit(&Inst::SseRR {
                op,
                precision,
                dst: Xmm::new(0),
                src: Xmm::new(1),
            });
            self.encoder.bind(done);
            self.encoder.emit(&Inst::StoreScalar {
                precision: Precision::F64,
                dst: slot(2),
                src: Xmm::new(0),
            });
        } else if shape == Shape::FloatToWideSat {
            let signed = (a >> 1) != 0;
            let is_f64 = (a & 1) != 0;
            let ret_zero = self.encoder.label();
            let ret_max = self.encoder.label();
            let ret_min = self.encoder.label();
            let done = self.encoder.label();
            self.encoder.emit(&Inst::LoadScalar {
                precision: if is_f64 { Precision::F64 } else { Precision::F32 },
                dst: Xmm::new(0),
                src: slot(0),
            });
            if !is_f64 {
                self.encoder.emit(&Inst::CvtFloatToFloat {
                    from: Precision::F32,
                    dst: Xmm::new(0),
                    src: Xmm::new(0),
                });
            }
            self.encoder.emit(&Inst::Ucomi {
                precision: Precision::F64,
                left: Xmm::new(0),
                right: Xmm::new(0),
            });
            self.encoder.emit(&Inst::Jcc {
                cond: Cond::P,
                target: ret_zero,
            });
            if !signed {
                self.encoder.emit(&Inst::Pxor {
                    dst: Xmm::new(1),
                    src: Xmm::new(1),
                });
                self.encoder.emit(&Inst::Ucomi {
                    precision: Precision::F64,
                    left: Xmm::new(0),
                    right: Xmm::new(1),
                });
                self.encoder.emit(&Inst::Jcc {
                    cond: Cond::B,
                    target: ret_zero,
                });
                self.encoder.emit(&Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    imm: 0x47f0_0000_0000_0000u64 as i64,
                });
                self.encoder.emit(&Inst::MovToXmm {
                    width: Width::W64,
                    dst: Xmm::new(1),
                    src: Gpr::Rax,
                });
                self.encoder.emit(&Inst::Ucomi {
                    precision: Precision::F64,
                    left: Xmm::new(0),
                    right: Xmm::new(1),
                });
                self.encoder.emit(&Inst::Jcc {
                    cond: Cond::Ae,
                    target: ret_max,
                });
                self.encoder.emit(&Inst::Call { target: Symbol(0) });
                self.encoder.emit(&Inst::Jmp { target: done });
                self.encoder.bind(ret_zero);
                self.encoder.emit(&Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::Rax,
                    src: Gpr::Rax,
                });
                self.encoder.emit(&Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::Rdx,
                    src: Gpr::Rdx,
                });
                self.encoder.emit(&Inst::Jmp { target: done });
                self.encoder.bind(ret_max);
                self.encoder.emit(&Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    imm: -1,
                });
                self.encoder.emit(&Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    imm: -1,
                });
                self.encoder.bind(ret_min);
            } else {
                self.encoder.emit(&Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    imm: 0x47e0_0000_0000_0000u64 as i64,
                });
                self.encoder.emit(&Inst::MovToXmm {
                    width: Width::W64,
                    dst: Xmm::new(1),
                    src: Gpr::Rax,
                });
                self.encoder.emit(&Inst::Ucomi {
                    precision: Precision::F64,
                    left: Xmm::new(0),
                    right: Xmm::new(1),
                });
                self.encoder.emit(&Inst::Jcc {
                    cond: Cond::Ae,
                    target: ret_max,
                });
                self.encoder.emit(&Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    imm: 0xc7e0_0000_0000_0000u64 as i64,
                });
                self.encoder.emit(&Inst::MovToXmm {
                    width: Width::W64,
                    dst: Xmm::new(1),
                    src: Gpr::Rax,
                });
                self.encoder.emit(&Inst::Ucomi {
                    precision: Precision::F64,
                    left: Xmm::new(0),
                    right: Xmm::new(1),
                });
                self.encoder.emit(&Inst::Jcc {
                    cond: Cond::Be,
                    target: ret_min,
                });
                self.encoder.emit(&Inst::Call { target: Symbol(0) });
                self.encoder.emit(&Inst::Jmp { target: done });
                self.encoder.bind(ret_zero);
                self.encoder.emit(&Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::Rax,
                    src: Gpr::Rax,
                });
                self.encoder.emit(&Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::Rdx,
                    src: Gpr::Rdx,
                });
                self.encoder.emit(&Inst::Jmp { target: done });
                self.encoder.bind(ret_max);
                self.encoder.emit(&Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    imm: -1,
                });
                self.encoder.emit(&Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    imm: i64::MAX,
                });
                self.encoder.emit(&Inst::Jmp { target: done });
                self.encoder.bind(ret_min);
                self.encoder.emit(&Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::Rax,
                    src: Gpr::Rax,
                });
                self.encoder.emit(&Inst::MovRI {
                    width: Width::W64,
                    dst: Gpr::Rdx,
                    imm: i64::MIN,
                });
            }
            self.encoder.bind(done);
            self.encoder.emit(&Inst::Lea {
                width: Width::W64,
                dst: Gpr::R10,
                src: slot(2),
            });
            self.encoder.emit(&Inst::Store {
                width: Width::W64,
                dst: Mem::base(Gpr::R10, 0),
                src: Gpr::Rax,
            });
            self.encoder.emit(&Inst::Store {
                width: Width::W64,
                dst: Mem::base(Gpr::R10, 8),
                src: Gpr::Rdx,
            });
        } else if shape == Shape::UtoF64 {
            let precision = PRECISIONS[b];
            let large = self.encoder.label();
            let done = self.encoder.label();
            self.encoder.emit(&load_plain(Gpr::Rax, 3, slot(0)));
            self.encoder.emit(&Inst::TestRR {
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::Rax,
            });
            self.encoder.emit(&Inst::Jcc {
                cond: Cond::S,
                target: large,
            });
            self.encoder.emit(&Inst::CvtIntToFloat {
                width: Width::W64,
                precision,
                dst: Xmm::new(0),
                src: Gpr::Rax,
            });
            self.encoder.emit(&Inst::Jmp { target: done });
            self.encoder.bind(large);
            self.encoder.emit(&Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::Rax,
            });
            self.encoder.emit(&Inst::ShiftRI {
                op: ShiftOp::Shr,
                width: Width::W64,
                dst: Gpr::Rax,
                amount: 1,
            });
            self.encoder.emit(&Inst::AluRI {
                op: AluOp::And,
                width: Width::W32,
                dst: Gpr::Rcx,
                imm: 1,
            });
            self.encoder.emit(&Inst::AluRR {
                op: AluOp::Or,
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::Rcx,
            });
            self.encoder.emit(&Inst::CvtIntToFloat {
                width: Width::W64,
                precision,
                dst: Xmm::new(0),
                src: Gpr::Rax,
            });
            self.encoder.emit(&Inst::SseRR {
                op: SseOp::Add,
                precision,
                dst: Xmm::new(0),
                src: Xmm::new(0),
            });
            self.encoder.bind(done);
            self.encoder.emit(&Inst::StoreScalar {
                precision: Precision::F64,
                dst: slot(2),
                src: Xmm::new(0),
            });
        } else if shape == Shape::ShuffleHalf {
            crate::stencil_vec::encode_shuffle_half(&mut self.encoder, a);
        } else if shape == Shape::WideAtomicStore {
            crate::stencil_vec::encode_wide_atomic_store(&mut self.encoder);
        } else if shape == Shape::WideAtomicRmw {
            crate::stencil_vec::encode_wide_atomic_rmw(&mut self.encoder, a);
        } else {
            let (mut insts, loop_start) = shape_insts(shape, a, b);
            if variant & KEEP != 0 {
                assert!(
                    chain_keep(shape, a) && insts.last() == Some(&store(2, Gpr::Rax)),
                    "kept stencils end by storing rax"
                );
                insts.pop();
            }
            if variant & IN_RAX != 0 {
                assert!(chain_in(shape, a, b), "stencil reads its first operand from rax");
                assert!(matches!(
                    insts.first(),
                    Some(Inst::Load { dst: Gpr::Rax, .. } | Inst::MovzxRM { dst: Gpr::Rax, .. } | Inst::MovsxRM { dst: Gpr::Rax, .. })
                ));
                insts.remove(0);
            }
            let label = loop_start.map(|_| self.encoder.label());
            for (index, inst) in insts.iter().enumerate() {
                if let (Some((start, end)), Some(label)) = (loop_start, label) {
                    if index == start {
                        self.encoder.bind(label);
                    }
                    if index == end {
                        self.encoder.emit(&Inst::Jcc {
                            cond: Cond::Ne,
                            target: label,
                        });
                    }
                }
                self.encoder.emit(inst);
            }
        }
        self.encoder.finish().expect("stencils are small");
        let mut imm8: Option<usize> = None;
        let mut imm16: Option<usize> = None;
        if matches!(
            shape,
            Shape::ShiftImm
                | Shape::VectorShiftImm
                | Shape::X86VecImm
                | Shape::BinImm8
                | Shape::HomeBinImm8
                | Shape::IcmpImm8
                | Shape::IcmpImmFlags8
                | Shape::CmpImm8
        ) || (matches!(shape, Shape::StoreSlotImm | Shape::StoreImm) && b == 0)
            || (matches!(shape, Shape::HomeCmpReg | Shape::HomeCmp32) && b == 12)
        {
            self.probe_encoder.clear();
            let mut other = match shape {
                Shape::ShiftImm => shift_imm(a, b, SHIFT_PROBES[1]),
                Shape::VectorShiftImm => crate::stencil_vec::vector_shift_imm_insts(a, b, SHIFT_PROBES[1]),
                Shape::X86VecImm => crate::stencil_vec::x86_vec_imm_insts(a, SHIFT_PROBES[1]),
                Shape::BinImm8 => bin_imm8_insts(a, b, IMM8_PROBES[1]),
                Shape::HomeBinImm8 => home_bin_imm8_insts(a, b, IMM8_PROBES[1]),
                Shape::IcmpImm8 | Shape::IcmpImmFlags8 => icmp_imm8_insts(shape, a, b, IMM8_PROBES[1]),
                Shape::CmpImm8 => cmp_imm8_insts(IMM8_PROBES[1]),
                Shape::StoreSlotImm | Shape::StoreImm => store_imm_insts(shape, a, b, IMM8_PROBES[1]),
                Shape::HomeCmpReg => home_cmp_imm8_insts(a, IMM8_PROBES[1]),
                Shape::HomeCmp32 => home_cmp32_imm8_insts(a, IMM8_PROBES[1]),
                _ => unreachable!(),
            };
            if variant & KEEP != 0 {
                other.pop();
            }
            if variant & IN_RAX != 0 {
                other.remove(0);
            }
            for inst in &other {
                self.probe_encoder.emit(inst);
            }
            self.probe_encoder.finish().expect("stencils are small");
            let mut diff_count = 0usize;
            let mut diff_first = 0usize;
            for at in 0..self.probe_encoder.bytes.len() {
                if self.probe_encoder.bytes[at] != self.encoder.bytes[at] {
                    if diff_count == 0 {
                        diff_first = at;
                    }
                    diff_count += 1;
                }
            }
            assert!(
                diff_count == 1 && self.probe_encoder.bytes.len() == self.encoder.bytes.len(),
                "shift amount is one byte"
            );
            imm8 = Some(diff_first);
        } else if matches!(shape, Shape::StoreSlotImm | Shape::StoreImm) && b == 1 {
            self.probe_encoder.clear();
            let mut other = store_imm_insts(shape, a, b, IMM16_PROBES[1]);
            if variant & IN_RAX != 0 {
                other.remove(0);
            }
            for inst in &other {
                self.probe_encoder.emit(inst);
            }
            self.probe_encoder.finish().expect("stencils are small");
            let mut diff_count = 0usize;
            let mut diff_first = 0usize;
            let mut diff_second = 0usize;
            for at in 0..self.probe_encoder.bytes.len() {
                if self.probe_encoder.bytes[at] != self.encoder.bytes[at] {
                    if diff_count == 0 {
                        diff_first = at;
                    } else if diff_count == 1 {
                        diff_second = at;
                    }
                    diff_count += 1;
                }
            }
            assert!(
                diff_count == 2 && diff_second == diff_first + 1 && self.probe_encoder.bytes.len() == self.encoder.bytes.len(),
                "imm16 is two contiguous bytes"
            );
            imm16 = Some(diff_first);
        }
        let code = &self.encoder.bytes;
        let start = self.bytes.len() as u32;
        let holes_start = self.holes.len() as u32;
        let mut at = 0;
        while at + 4 <= code.len() {
            let word = i32::from_le_bytes(code[at..at + 4].try_into().expect("four bytes"));
            let mut kind = DISP_SENTINELS
                .iter()
                .position(|sentinel| *sentinel == word)
                .map(|k| HoleKind::Disp(k as u8));
            if kind.is_none() && (word == IMM32_SENTINEL || word == IMM32_NEG_SENTINEL) {
                kind = Some(HoleKind::Imm32);
            }
            if kind.is_none()
                && at + 8 <= code.len()
                && i64::from_le_bytes(code[at..at + 8].try_into().expect("eight bytes")) == IMM64_SENTINEL
            {
                self.holes.push(Hole {
                    at: at as u16,
                    kind: HoleKind::Imm64,
                });
                at += 8;
                continue;
            }
            match kind {
                Some(kind) => {
                    self.holes.push(Hole { at: at as u16, kind });
                    at += 4;
                }
                None => at += 1,
            }
        }
        if let Some(at) = imm8 {
            self.holes.push(Hole {
                at: at as u16,
                kind: HoleKind::Imm8,
            });
        }
        if let Some(at) = imm16 {
            self.holes.push(Hole {
                at: at as u16,
                kind: HoleKind::Imm16,
            });
        }
        for reloc in &self.encoder.relocs {
            self.holes.push(Hole {
                at: reloc.offset as u16,
                kind: HoleKind::Reloc(reloc.kind, reloc.addend, reloc.symbol.0 as u8),
            });
        }
        self.bytes.extend_from_slice(code);
        Stencil {
            start,
            len: code.len() as u16,
            holes_start,
            holes_len: (self.holes.len() as u32 - holes_start) as u16,
        }
    }
}

const INLINE_BYTES_MAX: usize = 32;
const INLINE_HOLES_MAX: usize = 4;
const ARENA_STENCILS_CAP: usize = 16384;
const ARENA_EXTRA_BYTES_CAP: usize = 512 * 1024;
const ARENA_EXTRA_HOLES_CAP: usize = 16384;
const DUMMY_HOLE: Hole = Hole {
    at: 0,
    kind: HoleKind::Imm8,
};

#[derive(Clone, Copy)]
pub struct Baked {
    inline_bytes: [u8; INLINE_BYTES_MAX],
    inline_holes: [Hole; INLINE_HOLES_MAX],
    extra_bytes_off: u32,
    extra_holes_off: u32,
    bytes_len: u16,
    holes_len: u16,
}

impl Baked {
    #[inline]
    pub fn bytes(&self) -> &[u8] {
        if self.extra_bytes_off == u32::MAX {
            &self.inline_bytes[..self.bytes_len as usize]
        } else {
            let off = self.extra_bytes_off as usize;
            let len = self.bytes_len as usize;
            unsafe {
                let base = STENCIL_ARENA.extra_bytes.get().cast::<u8>();
                std::slice::from_raw_parts(base.add(off), len)
            }
        }
    }

    #[inline]
    pub fn holes(&self) -> &[Hole] {
        if self.extra_holes_off == u32::MAX {
            &self.inline_holes[..self.holes_len as usize]
        } else {
            let off = self.extra_holes_off as usize;
            let len = self.holes_len as usize;
            unsafe {
                let base = STENCIL_ARENA.extra_holes.get().cast::<Hole>();
                std::slice::from_raw_parts(base.add(off), len)
            }
        }
    }
}

struct StaticStencilArena {
    lock: std::sync::atomic::AtomicBool,
    stencils_len: std::cell::UnsafeCell<usize>,
    extra_bytes_len: std::cell::UnsafeCell<usize>,
    extra_holes_len: std::cell::UnsafeCell<usize>,
    stencils: std::cell::UnsafeCell<[std::mem::MaybeUninit<Baked>; ARENA_STENCILS_CAP]>,
    extra_bytes: std::cell::UnsafeCell<[u8; ARENA_EXTRA_BYTES_CAP]>,
    extra_holes: std::cell::UnsafeCell<[Hole; ARENA_EXTRA_HOLES_CAP]>,
}

unsafe impl Sync for StaticStencilArena {}

static STENCIL_ARENA: StaticStencilArena = StaticStencilArena {
    lock: std::sync::atomic::AtomicBool::new(false),
    stencils_len: std::cell::UnsafeCell::new(0),
    extra_bytes_len: std::cell::UnsafeCell::new(0),
    extra_holes_len: std::cell::UnsafeCell::new(0),
    stencils: std::cell::UnsafeCell::new([const { std::mem::MaybeUninit::uninit() }; ARENA_STENCILS_CAP]),
    extra_bytes: std::cell::UnsafeCell::new([0u8; ARENA_EXTRA_BYTES_CAP]),
    extra_holes: std::cell::UnsafeCell::new([DUMMY_HOLE; ARENA_EXTRA_HOLES_CAP]),
};

static SHARED_RBP: [std::sync::atomic::AtomicU32; SLOTS_MAX] = [const { std::sync::atomic::AtomicU32::new(0) }; SLOTS_MAX];
static SHARED_RSP: [std::sync::atomic::AtomicU32; SLOTS_MAX] = [const { std::sync::atomic::AtomicU32::new(0) }; SLOTS_MAX];

thread_local! {
    static SCRATCH_RBP: std::cell::RefCell<Table> = std::cell::RefCell::new(Table::new());
    static SCRATCH_RSP: std::cell::RefCell<Table> = std::cell::RefCell::new(Table::leaf());
}

#[cold]
#[inline(never)]
fn shared_bake(
    slot: &'static std::sync::atomic::AtomicU32,
    leaf: bool,
    shape: Shape,
    a: usize,
    b: usize,
    variant: usize,
) -> &'static Baked {
    let tls = if leaf { &SCRATCH_RSP } else { &SCRATCH_RBP };
    tls.with(|cell| {
        let mut table = cell.borrow_mut();
        let stencil = table.get(shape, a, b, variant);
        let start = stencil.start as usize;
        let len = stencil.len as usize;
        let hs = stencil.holes_start as usize;
        let hlen = stencil.holes_len as usize;
        let src_bytes = &table.bytes[start..start + len];
        let src_holes = &table.holes[hs..hs + hlen];

        while STENCIL_ARENA
            .lock
            .compare_exchange_weak(
                false,
                true,
                std::sync::atomic::Ordering::Acquire,
                std::sync::atomic::Ordering::Relaxed,
            )
            .is_err()
        {
            std::hint::spin_loop();
        }
        let existing = slot.load(std::sync::atomic::Ordering::Acquire);
        if existing != 0 {
            STENCIL_ARENA.lock.store(false, std::sync::atomic::Ordering::Release);
            return unsafe {
                let ptr = STENCIL_ARENA.stencils.get().cast::<std::mem::MaybeUninit<Baked>>();
                (*ptr.add(existing as usize - 1)).assume_init_ref()
            };
        }
        let result = unsafe {
            let idx = *STENCIL_ARENA.stencils_len.get();
            assert!(idx < ARENA_STENCILS_CAP, "static stencil arena exhausted");
            let mut inline_bytes = [0u8; INLINE_BYTES_MAX];
            let extra_bytes_off = if len <= INLINE_BYTES_MAX {
                inline_bytes[..len].copy_from_slice(src_bytes);
                u32::MAX
            } else {
                let boff = *STENCIL_ARENA.extra_bytes_len.get();
                assert!(boff + len <= ARENA_EXTRA_BYTES_CAP, "static stencil byte pool exhausted");
                let dst_ptr = STENCIL_ARENA.extra_bytes.get().cast::<u8>().add(boff);
                std::ptr::copy_nonoverlapping(src_bytes.as_ptr(), dst_ptr, len);
                *STENCIL_ARENA.extra_bytes_len.get() = boff + len;
                boff as u32
            };
            let mut inline_holes = [DUMMY_HOLE; INLINE_HOLES_MAX];
            let extra_holes_off = if hlen <= INLINE_HOLES_MAX {
                inline_holes[..hlen].copy_from_slice(src_holes);
                u32::MAX
            } else {
                let hoff = *STENCIL_ARENA.extra_holes_len.get();
                assert!(hoff + hlen <= ARENA_EXTRA_HOLES_CAP, "static stencil hole pool exhausted");
                let dst_ptr = STENCIL_ARENA.extra_holes.get().cast::<Hole>().add(hoff);
                std::ptr::copy_nonoverlapping(src_holes.as_ptr(), dst_ptr, hlen);
                *STENCIL_ARENA.extra_holes_len.get() = hoff + hlen;
                hoff as u32
            };
            let baked = Baked {
                inline_bytes,
                inline_holes,
                extra_bytes_off,
                extra_holes_off,
                bytes_len: len as u16,
                holes_len: hlen as u16,
            };
            let slot_ptr = STENCIL_ARENA.stencils.get().cast::<std::mem::MaybeUninit<Baked>>().add(idx);
            (*slot_ptr).write(baked);
            *STENCIL_ARENA.stencils_len.get() = idx + 1;
            slot.store((idx + 1) as u32, std::sync::atomic::Ordering::Release);
            (*slot_ptr).assume_init_ref()
        };
        STENCIL_ARENA.lock.store(false, std::sync::atomic::Ordering::Release);
        result
    })
}

#[inline]
pub fn shared_get(leaf: bool, shape: Shape, a: usize, b: usize, variant: usize) -> &'static Baked {
    let k = key(shape, a, b, variant);
    let slot = if leaf { &SHARED_RSP[k] } else { &SHARED_RBP[k] };
    let idx = slot.load(std::sync::atomic::Ordering::Acquire);
    if idx != 0 {
        return unsafe {
            let ptr = STENCIL_ARENA.stencils.get().cast::<std::mem::MaybeUninit<Baked>>();
            (*ptr.add(idx as usize - 1)).assume_init_ref()
        };
    }
    shared_bake(slot, leaf, shape, a, b, variant)
}

static PREWARMED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn prewarm_hot_stencils() {
    if PREWARMED.swap(true, std::sync::atomic::Ordering::AcqRel) {
        return;
    }
    for a in 0..6 {
        for variant in [0, DISP8, IN_RAX | DISP8, KEEP | DISP8, IN_RAX | KEEP | DISP8] {
            let _ = shared_get(true, Shape::BinImm8, a, 1, variant);
            let _ = shared_get(true, Shape::BinImm, a, 1, variant);
        }
    }
    for reg in 0..11 {
        let _ = shared_get(true, Shape::LoadRaxFromReg, reg, 0, DISP8);
    }
    for variant in [0, DISP8] {
        for reg in 0..6 {
            let _ = shared_get(true, Shape::RegStore, reg, 3, variant);
        }
        let _ = shared_get(true, Shape::ArgLoad, 0, 3, variant);
        let _ = shared_get(true, Shape::LoadRax, 0, 3, variant);
        let _ = shared_get(true, Shape::Prologue, 0, 0, variant);
        let _ = shared_get(true, Shape::Epilogue, 0, 0, variant);
        let _ = shared_get(false, Shape::CallStore, 0, 0, variant);
        let _ = shared_get(true, Shape::RetSlot, 3, 1, variant);
    }
}
