use nanorust_x86_64::inst::{AluOp, ExtendFrom, Scale, ShiftOp, UnaryOp};
use nanorust_x86_64::packed::{MovmskOp, PackedImmOp, PackedOp, PackedShiftOp};
use nanorust_x86_64::{Cond, Encoder, Gpr, Inst, Mem, Precision, Width, Xmm};

use crate::stencil::{IMM32_SENTINEL, IMM64_SENTINEL, WIDTHS, base_reg, load_plain_pub, slot_pub, store_pub};

fn load_vec(dst: Xmm, index: usize) -> Inst {
    Inst::LoadVector { dst, src: slot_pub(index) }
}

fn store_vec(index: usize, src: Xmm) -> Inst {
    Inst::StoreVector { dst: slot_pub(index), src }
}

fn load_xmm_splat64(insts: &mut Vec<Inst>, dst: Xmm, pattern: u64) {
    insts.push(Inst::MovRI {
        width: Width::W64,
        dst: Gpr::Rax,
        imm: pattern as i64,
    });
    insts.push(Inst::MovToXmm {
        width: Width::W64,
        dst,
        src: Gpr::Rax,
    });
    insts.push(Inst::Packed {
        op: PackedOp::Punpcklqdq,
        dst,
        src: dst,
    });
}

fn emit_vec_minmax(insts: &mut Vec<Inst>, lanes_idx: usize, is_min: bool, unsigned: bool) {
    let cmp_op = match lanes_idx {
        0 => PackedOp::Pcmpgtb,
        1 => PackedOp::Pcmpgtw,
        2 => PackedOp::Pcmpgtd,
        _ => unreachable!("minmax SSE2 lanes"),
    };
    if unsigned {
        let bias = match lanes_idx {
            0 => 0x8080_8080_8080_8080u64,
            1 => 0x8000_8000_8000_8000u64,
            2 => 0x8000_0000_8000_0000u64,
            _ => unreachable!(),
        };
        load_xmm_splat64(insts, Xmm::new(3), bias);
        insts.extend([
            Inst::MovapsRR {
                dst: Xmm::new(2),
                src: Xmm::new(0),
            },
            Inst::Packed {
                op: PackedOp::Pxor,
                dst: Xmm::new(2),
                src: Xmm::new(3),
            },
            Inst::MovapsRR {
                dst: Xmm::new(4),
                src: Xmm::new(1),
            },
            Inst::Packed {
                op: PackedOp::Pxor,
                dst: Xmm::new(4),
                src: Xmm::new(3),
            },
            Inst::Packed {
                op: cmp_op,
                dst: Xmm::new(2),
                src: Xmm::new(4),
            },
        ]);
    } else {
        insts.extend([
            Inst::MovapsRR {
                dst: Xmm::new(2),
                src: Xmm::new(0),
            },
            Inst::Packed {
                op: cmp_op,
                dst: Xmm::new(2),
                src: Xmm::new(1),
            },
        ]);
    }
    let (when_gt, when_le) = if is_min {
        (Xmm::new(1), Xmm::new(0))
    } else {
        (Xmm::new(0), Xmm::new(1))
    };
    insts.extend([
        Inst::MovapsRR {
            dst: Xmm::new(3),
            src: Xmm::new(2),
        },
        Inst::Packed {
            op: PackedOp::Pand,
            dst: Xmm::new(3),
            src: when_gt,
        },
        Inst::Packed {
            op: PackedOp::Pandn,
            dst: Xmm::new(2),
            src: when_le,
        },
        Inst::Packed {
            op: PackedOp::Por,
            dst: Xmm::new(2),
            src: Xmm::new(3),
        },
        store_vec(2, Xmm::new(2)),
    ]);
}

fn emit_i64x2_gpr(op_idx: usize) -> Vec<Inst> {
    let mut insts = vec![
        Inst::Lea {
            width: Width::W64,
            dst: Gpr::R8,
            src: slot_pub(0),
        },
        Inst::Lea {
            width: Width::W64,
            dst: Gpr::R9,
            src: slot_pub(1),
        },
        Inst::Lea {
            width: Width::W64,
            dst: Gpr::R10,
            src: slot_pub(2),
        },
    ];
    for off in [0i32, 8] {
        insts.push(Inst::Load {
            width: Width::W64,
            dst: Gpr::Rax,
            src: Mem::base(Gpr::R8, off),
        });
        insts.push(Inst::Load {
            width: Width::W64,
            dst: Gpr::Rcx,
            src: Mem::base(Gpr::R9, off),
        });
        match op_idx {
            2 => {
                insts.push(Inst::ImulRR {
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Gpr::Rcx,
                });
                insts.push(Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, off),
                    src: Gpr::Rax,
                });
            }
            8..=11 => {
                let cond = match op_idx {
                    8 => Cond::G,
                    9 => Cond::L,
                    10 => Cond::A,
                    _ => Cond::B,
                };
                insts.push(Inst::AluRR {
                    op: AluOp::Cmp,
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Gpr::Rcx,
                });
                insts.push(Inst::CmovRR {
                    cond,
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Gpr::Rcx,
                });
                insts.push(Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, off),
                    src: Gpr::Rax,
                });
            }
            14 | 15 => {
                let cond = if op_idx == 14 { Cond::E } else { Cond::G };
                insts.push(Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: Gpr::Rdx,
                    src: Gpr::Rdx,
                });
                insts.push(Inst::AluRR {
                    op: AluOp::Cmp,
                    width: Width::W64,
                    dst: Gpr::Rax,
                    src: Gpr::Rcx,
                });
                insts.push(Inst::Setcc { cond, dst: Gpr::Rdx });
                insts.push(Inst::Unary {
                    op: UnaryOp::Neg,
                    width: Width::W64,
                    dst: Gpr::Rdx,
                });
                insts.push(Inst::Store {
                    width: Width::W64,
                    dst: Mem::base(Gpr::R10, off),
                    src: Gpr::Rdx,
                });
            }
            _ => unreachable!("unsupported i64x2 gpr vector op"),
        }
    }
    insts
}

pub fn vector_insts(op_idx: usize, lanes_idx: usize) -> Vec<Inst> {
    if lanes_idx == 3 && matches!(op_idx, 2 | 8 | 9 | 10 | 11 | 15) {
        return emit_i64x2_gpr(op_idx);
    }
    let mut insts = vec![load_vec(Xmm::new(0), 0), load_vec(Xmm::new(1), 1)];
    if let Some(packed) = direct_packed_op(op_idx, lanes_idx) {
        insts.push(Inst::Packed {
            op: packed,
            dst: Xmm::new(0),
            src: Xmm::new(1),
        });
        insts.push(store_vec(2, Xmm::new(0)));
        return insts;
    }
    match (op_idx, lanes_idx) {
        (14, 3) => {
            insts.extend([
                Inst::Packed {
                    op: PackedOp::Pcmpeqd,
                    dst: Xmm::new(0),
                    src: Xmm::new(1),
                },
                Inst::PackedImm {
                    op: PackedImmOp::Pshufd,
                    dst: Xmm::new(2),
                    src: Xmm::new(0),
                    imm: 0xb1,
                },
                Inst::Packed {
                    op: PackedOp::Pand,
                    dst: Xmm::new(0),
                    src: Xmm::new(2),
                },
                store_vec(2, Xmm::new(0)),
            ]);
        }
        (14 | 16 | 17 | 18, 4 | 5) => {
            let imm = match op_idx {
                14 => 0,
                16 => 1,
                17 => 2,
                _ => 3,
            };
            let op = if lanes_idx == 4 { PackedImmOp::Cmpps } else { PackedImmOp::Cmppd };
            insts.push(Inst::PackedImm {
                op,
                dst: Xmm::new(0),
                src: Xmm::new(1),
                imm,
            });
            insts.push(store_vec(2, Xmm::new(0)));
        }
        (2, 2) => {
            insts.extend([
                Inst::MovapsRR {
                    dst: Xmm::new(2),
                    src: Xmm::new(0),
                },
                Inst::Packed {
                    op: PackedOp::Pmuludq,
                    dst: Xmm::new(2),
                    src: Xmm::new(1),
                },
                Inst::MovapsRR {
                    dst: Xmm::new(3),
                    src: Xmm::new(0),
                },
                Inst::PackedShiftImm {
                    op: PackedShiftOp::Psrlq,
                    dst: Xmm::new(3),
                    imm: 32,
                },
                Inst::MovapsRR {
                    dst: Xmm::new(4),
                    src: Xmm::new(1),
                },
                Inst::PackedShiftImm {
                    op: PackedShiftOp::Psrlq,
                    dst: Xmm::new(4),
                    imm: 32,
                },
                Inst::Packed {
                    op: PackedOp::Pmuludq,
                    dst: Xmm::new(3),
                    src: Xmm::new(4),
                },
                Inst::PackedImm {
                    op: PackedImmOp::Pshufd,
                    dst: Xmm::new(2),
                    src: Xmm::new(2),
                    imm: 0x08,
                },
                Inst::PackedImm {
                    op: PackedImmOp::Pshufd,
                    dst: Xmm::new(3),
                    src: Xmm::new(3),
                    imm: 0x08,
                },
                Inst::Packed {
                    op: PackedOp::Punpckldq,
                    dst: Xmm::new(2),
                    src: Xmm::new(3),
                },
                store_vec(2, Xmm::new(2)),
            ]);
        }
        (2, 0) => {
            insts.extend([
                Inst::Packed {
                    op: PackedOp::Pxor,
                    dst: Xmm::new(2),
                    src: Xmm::new(2),
                },
                Inst::MovapsRR {
                    dst: Xmm::new(3),
                    src: Xmm::new(0),
                },
                Inst::Packed {
                    op: PackedOp::Punpcklbw,
                    dst: Xmm::new(3),
                    src: Xmm::new(2),
                },
                Inst::MovapsRR {
                    dst: Xmm::new(4),
                    src: Xmm::new(1),
                },
                Inst::Packed {
                    op: PackedOp::Punpcklbw,
                    dst: Xmm::new(4),
                    src: Xmm::new(2),
                },
                Inst::Packed {
                    op: PackedOp::Pmullw,
                    dst: Xmm::new(3),
                    src: Xmm::new(4),
                },
                Inst::MovapsRR {
                    dst: Xmm::new(5),
                    src: Xmm::new(0),
                },
                Inst::Packed {
                    op: PackedOp::Punpckhbw,
                    dst: Xmm::new(5),
                    src: Xmm::new(2),
                },
                Inst::MovapsRR {
                    dst: Xmm::new(6),
                    src: Xmm::new(1),
                },
                Inst::Packed {
                    op: PackedOp::Punpckhbw,
                    dst: Xmm::new(6),
                    src: Xmm::new(2),
                },
                Inst::Packed {
                    op: PackedOp::Pmullw,
                    dst: Xmm::new(5),
                    src: Xmm::new(6),
                },
            ]);
            load_xmm_splat64(&mut insts, Xmm::new(2), 0x00ff_00ff_00ff_00ff);
            insts.extend([
                Inst::Packed {
                    op: PackedOp::Pand,
                    dst: Xmm::new(3),
                    src: Xmm::new(2),
                },
                Inst::Packed {
                    op: PackedOp::Pand,
                    dst: Xmm::new(5),
                    src: Xmm::new(2),
                },
                Inst::Packed {
                    op: PackedOp::Packuswb,
                    dst: Xmm::new(3),
                    src: Xmm::new(5),
                },
                store_vec(2, Xmm::new(3)),
            ]);
        }
        (29, 2) => {
            load_xmm_splat64(&mut insts, Xmm::new(2), 0x0000_8000_0000_8000);
            load_xmm_splat64(&mut insts, Xmm::new(3), 0x8000_8000_8000_8000);
            for (src, dst) in [(Xmm::new(0), Xmm::new(4)), (Xmm::new(1), Xmm::new(5))] {
                insts.extend([
                    Inst::MovapsRR { dst, src },
                    Inst::PackedShiftImm {
                        op: PackedShiftOp::Psrad,
                        dst,
                        imm: 31,
                    },
                    Inst::Packed {
                        op: PackedOp::Pandn,
                        dst,
                        src,
                    },
                    Inst::Packed {
                        op: PackedOp::Psubd,
                        dst,
                        src: Xmm::new(2),
                    },
                ]);
            }
            insts.extend([
                Inst::Packed {
                    op: PackedOp::Packssdw,
                    dst: Xmm::new(4),
                    src: Xmm::new(5),
                },
                Inst::Packed {
                    op: PackedOp::Pxor,
                    dst: Xmm::new(4),
                    src: Xmm::new(3),
                },
                store_vec(2, Xmm::new(4)),
            ]);
        }
        (8..=11, 0..=2) => {
            let is_min = matches!(op_idx, 8 | 10);
            let unsigned = matches!(op_idx, 10 | 11);
            emit_vec_minmax(&mut insts, lanes_idx, is_min, unsigned);
        }
        _ => unreachable!("unsupported vector stencil op={op_idx} lanes={lanes_idx}"),
    }
    insts
}

fn direct_packed_op(op_idx: usize, lanes_idx: usize) -> Option<PackedOp> {
    Some(match (op_idx, lanes_idx) {
        (4, _) => PackedOp::Pand,
        (5, _) => PackedOp::Por,
        (6, _) => PackedOp::Pxor,
        (7, _) => PackedOp::Pandn,
        (0, 0) => PackedOp::Paddb,
        (0, 1) => PackedOp::Paddw,
        (0, 2) => PackedOp::Paddd,
        (0, 3) => PackedOp::Paddq,
        (0, 4) => PackedOp::Addps,
        (0, 5) => PackedOp::Addpd,
        (1, 0) => PackedOp::Psubb,
        (1, 1) => PackedOp::Psubw,
        (1, 2) => PackedOp::Psubd,
        (1, 3) => PackedOp::Psubq,
        (1, 4) => PackedOp::Subps,
        (1, 5) => PackedOp::Subpd,
        (2, 1) => PackedOp::Pmullw,
        (2, 4) => PackedOp::Mulps,
        (2, 5) => PackedOp::Mulpd,
        (3, 4) => PackedOp::Divps,
        (3, 5) => PackedOp::Divpd,
        (8, 1) => PackedOp::Pminsw,
        (9, 1) => PackedOp::Pmaxsw,
        (10, 0) => PackedOp::Pminub,
        (11, 0) => PackedOp::Pmaxub,
        (12, 4) => PackedOp::Minps,
        (12, 5) => PackedOp::Minpd,
        (13, 4) => PackedOp::Maxps,
        (13, 5) => PackedOp::Maxpd,
        (14, 0) => PackedOp::Pcmpeqb,
        (14, 1) => PackedOp::Pcmpeqw,
        (14, 2) => PackedOp::Pcmpeqd,
        (15, 0) => PackedOp::Pcmpgtb,
        (15, 1) => PackedOp::Pcmpgtw,
        (15, 2) => PackedOp::Pcmpgtd,
        (19, 0) => PackedOp::Pavgb,
        (19, 1) => PackedOp::Pavgw,
        (20, 0) => PackedOp::Paddsb,
        (20, 1) => PackedOp::Paddsw,
        (21, 0) => PackedOp::Paddusb,
        (21, 1) => PackedOp::Paddusw,
        (22, 0) => PackedOp::Psubsb,
        (22, 1) => PackedOp::Psubsw,
        (23, 0) => PackedOp::Psubusb,
        (23, 1) => PackedOp::Psubusw,
        (24, 1) => PackedOp::Pmulhw,
        (25, 1) => PackedOp::Pmulhuw,
        (26, 0) => PackedOp::Punpcklbw,
        (26, 1) => PackedOp::Punpcklwd,
        (26, 2) => PackedOp::Punpckldq,
        (26, 3) => PackedOp::Punpcklqdq,
        (26, 4) => PackedOp::Unpcklps,
        (26, 5) => PackedOp::Unpcklpd,
        (27, 0) => PackedOp::Punpckhbw,
        (27, 1) => PackedOp::Punpckhwd,
        (27, 2) => PackedOp::Punpckhdq,
        (27, 3) => PackedOp::Punpckhqdq,
        (27, 4) => PackedOp::Unpckhps,
        (27, 5) => PackedOp::Unpckhpd,
        (28, 1) => PackedOp::Packsswb,
        (28, 2) => PackedOp::Packssdw,
        (29, 1) => PackedOp::Packuswb,
        _ => return None,
    })
}

pub fn vector_shift_insts(a: usize, lanes_idx: usize) -> Vec<Inst> {
    let shift_op = a / 5;
    let width_code = a % 5;
    let op = match (shift_op, lanes_idx) {
        (0, 1) => PackedOp::Psllw,
        (0, 2) => PackedOp::Pslld,
        (0, 3) => PackedOp::Psllq,
        (1, 1) => PackedOp::Psrlw,
        (1, 2) => PackedOp::Psrld,
        (1, 3) => PackedOp::Psrlq,
        (2, 1) => PackedOp::Psraw,
        (2, 2) => PackedOp::Psrad,
        _ => unreachable!("unsupported vector shift op={shift_op} lanes={lanes_idx}"),
    };
    let mut insts = vec![load_vec(Xmm::new(0), 0)];
    if width_code == 4 {
        insts.extend([
            Inst::Lea {
                width: Width::W64,
                dst: Gpr::R8,
                src: slot_pub(1),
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
            Inst::MovRI {
                width: Width::W64,
                dst: Gpr::Rcx,
                imm: -1,
            },
            Inst::TestRR {
                width: Width::W64,
                dst: Gpr::Rdx,
                src: Gpr::Rdx,
            },
            Inst::CmovRR {
                cond: Cond::Ne,
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::Rcx,
            },
        ]);
    } else {
        insts.push(load_plain_pub(Gpr::Rax, width_code, slot_pub(1)));
    }
    insts.extend([
        Inst::MovToXmm {
            width: Width::W64,
            dst: Xmm::new(1),
            src: Gpr::Rax,
        },
        Inst::Packed {
            op,
            dst: Xmm::new(0),
            src: Xmm::new(1),
        },
        store_vec(2, Xmm::new(0)),
    ]);
    insts
}

pub fn vector_shift_imm_insts(shift_op: usize, lanes_idx: usize, amount: u8) -> Vec<Inst> {
    let op = match (shift_op, lanes_idx) {
        (0, 1) => PackedShiftOp::Psllw,
        (0, 2) => PackedShiftOp::Pslld,
        (0, 3) => PackedShiftOp::Psllq,
        (1, 1) => PackedShiftOp::Psrlw,
        (1, 2) => PackedShiftOp::Psrld,
        (1, 3) => PackedShiftOp::Psrlq,
        (2, 1) => PackedShiftOp::Psraw,
        (2, 2) => PackedShiftOp::Psrad,
        _ => unreachable!("unsupported vector shift imm op={shift_op} lanes={lanes_idx}"),
    };
    vec![
        load_vec(Xmm::new(0), 0),
        Inst::PackedShiftImm {
            op,
            dst: Xmm::new(0),
            imm: amount,
        },
        store_vec(2, Xmm::new(0)),
    ]
}

pub fn splat_insts(lanes_idx: usize) -> Vec<Inst> {
    match lanes_idx {
        0 => vec![
            load_plain_pub(Gpr::Rax, 0, slot_pub(0)),
            Inst::MovToXmm {
                width: Width::W32,
                dst: Xmm::new(0),
                src: Gpr::Rax,
            },
            Inst::Packed {
                op: PackedOp::Punpcklbw,
                dst: Xmm::new(0),
                src: Xmm::new(0),
            },
            Inst::PackedImm {
                op: PackedImmOp::Pshuflw,
                dst: Xmm::new(0),
                src: Xmm::new(0),
                imm: 0,
            },
            Inst::PackedImm {
                op: PackedImmOp::Pshufd,
                dst: Xmm::new(0),
                src: Xmm::new(0),
                imm: 0,
            },
            store_vec(2, Xmm::new(0)),
        ],
        1 => vec![
            load_plain_pub(Gpr::Rax, 1, slot_pub(0)),
            Inst::MovToXmm {
                width: Width::W32,
                dst: Xmm::new(0),
                src: Gpr::Rax,
            },
            Inst::PackedImm {
                op: PackedImmOp::Pshuflw,
                dst: Xmm::new(0),
                src: Xmm::new(0),
                imm: 0,
            },
            Inst::PackedImm {
                op: PackedImmOp::Pshufd,
                dst: Xmm::new(0),
                src: Xmm::new(0),
                imm: 0,
            },
            store_vec(2, Xmm::new(0)),
        ],
        2 => vec![
            load_plain_pub(Gpr::Rax, 2, slot_pub(0)),
            Inst::MovToXmm {
                width: Width::W32,
                dst: Xmm::new(0),
                src: Gpr::Rax,
            },
            Inst::PackedImm {
                op: PackedImmOp::Pshufd,
                dst: Xmm::new(0),
                src: Xmm::new(0),
                imm: 0,
            },
            store_vec(2, Xmm::new(0)),
        ],
        3 => vec![
            load_plain_pub(Gpr::Rax, 3, slot_pub(0)),
            Inst::MovToXmm {
                width: Width::W64,
                dst: Xmm::new(0),
                src: Gpr::Rax,
            },
            Inst::Packed {
                op: PackedOp::Punpcklqdq,
                dst: Xmm::new(0),
                src: Xmm::new(0),
            },
            store_vec(2, Xmm::new(0)),
        ],
        4 => vec![
            Inst::LoadScalar {
                precision: Precision::F32,
                dst: Xmm::new(0),
                src: slot_pub(0),
            },
            Inst::PackedImm {
                op: PackedImmOp::Shufps,
                dst: Xmm::new(0),
                src: Xmm::new(0),
                imm: 0,
            },
            store_vec(2, Xmm::new(0)),
        ],
        5 => vec![
            Inst::LoadScalar {
                precision: Precision::F64,
                dst: Xmm::new(0),
                src: slot_pub(0),
            },
            Inst::Packed {
                op: PackedOp::Unpcklpd,
                dst: Xmm::new(0),
                src: Xmm::new(0),
            },
            store_vec(2, Xmm::new(0)),
        ],
        _ => unreachable!("unsupported splat lanes"),
    }
}

pub fn extract_lane_insts(lane: usize, lanes_idx: usize) -> Vec<Inst> {
    let (width_code, bytes) = match lanes_idx {
        0 => (0, 1i32),
        1 => (1, 2),
        2 | 4 => (2, 4),
        3 | 5 => (3, 8),
        _ => unreachable!("unsupported extract lanes"),
    };
    let off = (lane as i32) * bytes;
    vec![
        Inst::Lea {
            width: Width::W64,
            dst: Gpr::R8,
            src: slot_pub(0),
        },
        load_plain_pub(Gpr::Rax, width_code, Mem::base(Gpr::R8, off)),
        store_pub(2, Gpr::Rax),
    ]
}

pub fn insert_lane_insts(lane: usize, lanes_idx: usize) -> Vec<Inst> {
    let (width, bytes) = match lanes_idx {
        0 => (Width::W8, 1i32),
        1 => (Width::W16, 2),
        2 | 4 => (Width::W32, 4),
        3 | 5 => (Width::W64, 8),
        _ => unreachable!("unsupported insert lanes"),
    };
    let off = (lane as i32) * bytes;
    vec![
        load_vec(Xmm::new(0), 0),
        load_plain_pub(Gpr::Rax, 3, slot_pub(1)),
        Inst::Lea {
            width: Width::W64,
            dst: Gpr::R10,
            src: slot_pub(2),
        },
        Inst::StoreVector {
            dst: Mem::base(Gpr::R10, 0),
            src: Xmm::new(0),
        },
        Inst::Store {
            width,
            dst: Mem::base(Gpr::R10, off),
            src: Gpr::Rax,
        },
    ]
}

pub fn movemask_insts(lanes_idx: usize) -> Vec<Inst> {
    let op = match lanes_idx {
        0 => MovmskOp::Pmovmskb,
        2 | 4 => MovmskOp::Movmskps,
        3 | 5 => MovmskOp::Movmskpd,
        _ => unreachable!("unsupported movemask lanes"),
    };
    vec![
        load_vec(Xmm::new(0), 0),
        Inst::Movmsk {
            op,
            dst: Gpr::Rax,
            src: Xmm::new(0),
        },
        store_pub(2, Gpr::Rax),
    ]
}

pub fn encode_shuffle_half(encoder: &mut Encoder, half: usize) {
    let loop_head = encoder.label();
    let from_b = encoder.label();
    let merge = encoder.label();
    encoder.emit(&Inst::Lea {
        width: Width::W64,
        dst: Gpr::R8,
        src: slot_pub(0),
    });
    encoder.emit(&Inst::Lea {
        width: Width::W64,
        dst: Gpr::R9,
        src: slot_pub(1),
    });
    encoder.emit(&Inst::MovRI {
        width: Width::W64,
        dst: Gpr::R10,
        imm: IMM64_SENTINEL,
    });
    encoder.emit(&Inst::AluRR {
        op: AluOp::Xor,
        width: Width::W32,
        dst: Gpr::Rax,
        src: Gpr::Rax,
    });
    encoder.emit(&Inst::MovRI {
        width: Width::W32,
        dst: Gpr::Rcx,
        imm: 8,
    });
    encoder.bind(loop_head);
    encoder.emit(&Inst::ShiftRI {
        op: ShiftOp::Shl,
        width: Width::W64,
        dst: Gpr::Rax,
        amount: 8,
    });
    encoder.emit(&Inst::MovRR {
        width: Width::W32,
        dst: Gpr::Rdx,
        src: Gpr::R10,
    });
    encoder.emit(&Inst::AluRI {
        op: AluOp::And,
        width: Width::W32,
        dst: Gpr::Rdx,
        imm: 0x1f,
    });
    encoder.emit(&Inst::AluRI {
        op: AluOp::Cmp,
        width: Width::W32,
        dst: Gpr::Rdx,
        imm: 16,
    });
    encoder.emit(&Inst::Jcc {
        cond: Cond::Ae,
        target: from_b,
    });
    encoder.emit(&Inst::MovzxRM {
        from: ExtendFrom::W8,
        to: Width::W32,
        dst: Gpr::R11,
        src: Mem::indexed(Gpr::R8, Gpr::Rdx, Scale::S1, 0),
    });
    encoder.emit(&Inst::Jmp { target: merge });
    encoder.bind(from_b);
    encoder.emit(&Inst::MovzxRM {
        from: ExtendFrom::W8,
        to: Width::W32,
        dst: Gpr::R11,
        src: Mem::indexed(Gpr::R9, Gpr::Rdx, Scale::S1, -16),
    });
    encoder.bind(merge);
    encoder.emit(&Inst::AluRR {
        op: AluOp::Or,
        width: Width::W64,
        dst: Gpr::Rax,
        src: Gpr::R11,
    });
    encoder.emit(&Inst::ShiftRI {
        op: ShiftOp::Shr,
        width: Width::W64,
        dst: Gpr::R10,
        amount: 8,
    });
    encoder.emit(&Inst::AluRI {
        op: AluOp::Sub,
        width: Width::W32,
        dst: Gpr::Rcx,
        imm: 1,
    });
    encoder.emit(&Inst::Jcc {
        cond: Cond::Ne,
        target: loop_head,
    });
    encoder.emit(&Inst::Lea {
        width: Width::W64,
        dst: Gpr::R10,
        src: slot_pub(2),
    });
    encoder.emit(&Inst::Store {
        width: Width::W64,
        dst: Mem::base(Gpr::R10, if half == 0 { 0 } else { 8 }),
        src: Gpr::Rax,
    });
}

pub fn x86_vec_insts(a: usize) -> Vec<Inst> {
    match a {
        7 => vec![
            load_vec(Xmm::new(0), 0),
            Inst::Packed {
                op: PackedOp::Aesimc,
                dst: Xmm::new(0),
                src: Xmm::new(0),
            },
            store_vec(2, Xmm::new(0)),
        ],
        10 | 11 => {
            let op = if a == 10 { PackedOp::Sha256rnds2 } else { PackedOp::Pblendvb };
            vec![
                load_vec(Xmm::new(1), 0),
                load_vec(Xmm::new(2), 1),
                load_vec(Xmm::new(0), 3),
                Inst::Packed {
                    op,
                    dst: Xmm::new(1),
                    src: Xmm::new(2),
                },
                store_vec(2, Xmm::new(1)),
            ]
        }
        _ => {
            let op = match a {
                0 => PackedOp::Pmaddwd,
                1 => PackedOp::Psadbw,
                2 => PackedOp::Pshufb,
                3 => PackedOp::Aesenc,
                4 => PackedOp::Aesenclast,
                5 => PackedOp::Aesdec,
                6 => PackedOp::Aesdeclast,
                8 => PackedOp::Sha256msg1,
                9 => PackedOp::Sha256msg2,
                _ => unreachable!("unsupported x86 vec op"),
            };
            vec![
                load_vec(Xmm::new(0), 0),
                load_vec(Xmm::new(1), 1),
                Inst::Packed {
                    op,
                    dst: Xmm::new(0),
                    src: Xmm::new(1),
                },
                store_vec(2, Xmm::new(0)),
            ]
        }
    }
}

pub fn x86_vec_imm_insts(a: usize, imm: u8) -> Vec<Inst> {
    if a == 3 {
        return vec![
            load_vec(Xmm::new(0), 0),
            Inst::PackedImm {
                op: PackedImmOp::Aeskeygenassist,
                dst: Xmm::new(0),
                src: Xmm::new(0),
                imm,
            },
            store_vec(2, Xmm::new(0)),
        ];
    }
    let op = match a {
        0 => PackedImmOp::Palignr,
        1 => PackedImmOp::Pblendw,
        2 => PackedImmOp::Pclmulqdq,
        _ => unreachable!("unsupported x86 vec imm op"),
    };
    vec![
        load_vec(Xmm::new(0), 0),
        load_vec(Xmm::new(1), 1),
        Inst::PackedImm {
            op,
            dst: Xmm::new(0),
            src: Xmm::new(1),
            imm,
        },
        store_vec(2, Xmm::new(0)),
    ]
}

pub fn x86_crc32_insts(b: usize) -> Vec<Inst> {
    let acc_w = if b == 3 { 3 } else { 2 };
    vec![
        load_plain_pub(Gpr::Rax, acc_w, slot_pub(0)),
        load_plain_pub(Gpr::Rcx, b, slot_pub(1)),
        Inst::Crc32 {
            width: WIDTHS[b],
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        },
        store_pub(2, Gpr::Rax),
    ]
}

pub fn wide_atomic_load_insts() -> Vec<Inst> {
    vec![
        Inst::Push { src: Gpr::Rbx },
        load_plain_pub(Gpr::R8, 3, slot_pub(0)),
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
        Inst::AluRR {
            op: AluOp::Xor,
            width: Width::W32,
            dst: Gpr::Rbx,
            src: Gpr::Rbx,
        },
        Inst::AluRR {
            op: AluOp::Xor,
            width: Width::W32,
            dst: Gpr::Rcx,
            src: Gpr::Rcx,
        },
        Inst::LockCmpxchg16b {
            dst: Mem::base(Gpr::R8, 0),
        },
        Inst::Lea {
            width: Width::W64,
            dst: Gpr::R10,
            src: slot_pub(2),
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
        Inst::Pop { dst: Gpr::Rbx },
    ]
}

pub fn wide_atomic_cas_insts() -> Vec<Inst> {
    vec![
        Inst::Push { src: Gpr::Rbx },
        load_plain_pub(Gpr::R8, 3, slot_pub(0)),
        Inst::Lea {
            width: Width::W64,
            dst: Gpr::R9,
            src: slot_pub(1),
        },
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
        Inst::Lea {
            width: Width::W64,
            dst: Gpr::R9,
            src: slot_pub(3),
        },
        Inst::Load {
            width: Width::W64,
            dst: Gpr::Rbx,
            src: Mem::base(Gpr::R9, 0),
        },
        Inst::Load {
            width: Width::W64,
            dst: Gpr::Rcx,
            src: Mem::base(Gpr::R9, 8),
        },
        Inst::LockCmpxchg16b {
            dst: Mem::base(Gpr::R8, 0),
        },
        Inst::Setcc {
            cond: Cond::E,
            dst: Gpr::Rsi,
        },
        Inst::MovzxRR {
            from: ExtendFrom::W8,
            to: Width::W32,
            dst: Gpr::Rsi,
            src: Gpr::Rsi,
        },
        Inst::Lea {
            width: Width::W64,
            dst: Gpr::R10,
            src: slot_pub(2),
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
        Inst::Store {
            width: Width::W64,
            dst: Mem::base(base_reg(), IMM32_SENTINEL),
            src: Gpr::Rsi,
        },
        Inst::Pop { dst: Gpr::Rbx },
    ]
}

pub fn encode_wide_atomic_store(encoder: &mut Encoder) {
    let loop_head = encoder.label();
    encoder.emit(&Inst::Push { src: Gpr::Rbx });
    encoder.emit(&load_plain_pub(Gpr::R8, 3, slot_pub(0)));
    encoder.emit(&Inst::Lea {
        width: Width::W64,
        dst: Gpr::R9,
        src: slot_pub(1),
    });
    encoder.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::Rbx,
        src: Mem::base(Gpr::R9, 0),
    });
    encoder.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::Rcx,
        src: Mem::base(Gpr::R9, 8),
    });
    encoder.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::Rax,
        src: Mem::base(Gpr::R8, 0),
    });
    encoder.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::Rdx,
        src: Mem::base(Gpr::R8, 8),
    });
    encoder.bind(loop_head);
    encoder.emit(&Inst::LockCmpxchg16b {
        dst: Mem::base(Gpr::R8, 0),
    });
    encoder.emit(&Inst::Jcc {
        cond: Cond::Ne,
        target: loop_head,
    });
    encoder.emit(&Inst::Pop { dst: Gpr::Rbx });
}

pub fn encode_wide_atomic_rmw(encoder: &mut Encoder, rmw_idx: usize) {
    let loop_head = encoder.label();
    encoder.emit(&Inst::Push { src: Gpr::Rbx });
    encoder.emit(&load_plain_pub(Gpr::R8, 3, slot_pub(0)));
    encoder.emit(&Inst::Lea {
        width: Width::W64,
        dst: Gpr::R9,
        src: slot_pub(1),
    });
    encoder.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::R10,
        src: Mem::base(Gpr::R9, 0),
    });
    encoder.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::R11,
        src: Mem::base(Gpr::R9, 8),
    });
    encoder.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::Rax,
        src: Mem::base(Gpr::R8, 0),
    });
    encoder.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::Rdx,
        src: Mem::base(Gpr::R8, 8),
    });
    encoder.bind(loop_head);
    match rmw_idx {
        0 => {
            encoder.emit(&Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rbx,
                src: Gpr::R10,
            });
            encoder.emit(&Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::R11,
            });
        }
        1..=6 => {
            encoder.emit(&Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rbx,
                src: Gpr::Rax,
            });
            encoder.emit(&Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::Rdx,
            });
            let (lo_op, hi_op) = match rmw_idx {
                1 => (AluOp::Add, AluOp::Adc),
                2 => (AluOp::Sub, AluOp::Sbb),
                3 | 4 => (AluOp::And, AluOp::And),
                5 => (AluOp::Or, AluOp::Or),
                _ => (AluOp::Xor, AluOp::Xor),
            };
            encoder.emit(&Inst::AluRR {
                op: lo_op,
                width: Width::W64,
                dst: Gpr::Rbx,
                src: Gpr::R10,
            });
            encoder.emit(&Inst::AluRR {
                op: hi_op,
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::R11,
            });
            if rmw_idx == 4 {
                encoder.emit(&Inst::Unary {
                    op: UnaryOp::Not,
                    width: Width::W64,
                    dst: Gpr::Rbx,
                });
                encoder.emit(&Inst::Unary {
                    op: UnaryOp::Not,
                    width: Width::W64,
                    dst: Gpr::Rcx,
                });
            }
        }
        7..=10 => {
            let cond = match rmw_idx {
                7 => Cond::L,
                8 => Cond::Ge,
                9 => Cond::B,
                _ => Cond::Ae,
            };
            encoder.emit(&Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rbx,
                src: Gpr::Rax,
            });
            encoder.emit(&Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::Rdx,
            });
            encoder.emit(&Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rsi,
                src: Gpr::Rdx,
            });
            encoder.emit(&Inst::AluRR {
                op: AluOp::Cmp,
                width: Width::W64,
                dst: Gpr::Rax,
                src: Gpr::R10,
            });
            encoder.emit(&Inst::AluRR {
                op: AluOp::Sbb,
                width: Width::W64,
                dst: Gpr::Rsi,
                src: Gpr::R11,
            });
            encoder.emit(&Inst::CmovRR {
                cond,
                width: Width::W64,
                dst: Gpr::Rbx,
                src: Gpr::R10,
            });
            encoder.emit(&Inst::CmovRR {
                cond,
                width: Width::W64,
                dst: Gpr::Rcx,
                src: Gpr::R11,
            });
        }
        _ => unreachable!("unsupported wide atomic rmw op"),
    }
    encoder.emit(&Inst::LockCmpxchg16b {
        dst: Mem::base(Gpr::R8, 0),
    });
    encoder.emit(&Inst::Jcc {
        cond: Cond::Ne,
        target: loop_head,
    });
    encoder.emit(&Inst::Lea {
        width: Width::W64,
        dst: Gpr::R9,
        src: slot_pub(2),
    });
    encoder.emit(&Inst::Store {
        width: Width::W64,
        dst: Mem::base(Gpr::R9, 0),
        src: Gpr::Rax,
    });
    encoder.emit(&Inst::Store {
        width: Width::W64,
        dst: Mem::base(Gpr::R9, 8),
        src: Gpr::Rdx,
    });
    encoder.emit(&Inst::Pop { dst: Gpr::Rbx });
}
