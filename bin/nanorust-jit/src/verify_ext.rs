use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;

use nanorust_backend::{OptLevel, Target, compile_module};
use nanorust_interp::{BasicHost, Interp};
use nanorust_ir::{
    AbiParam, AtomicOrdering, BinaryOp, Body, CallConv, CastOp, Data, DataInit, FuncId, FunctionBuilder, IntCC, Lanes, Linkage, MemFlags,
    Module, ParamKind, Reloc, RmwOp, Signature, SymbolRef, Type, VectorOp, VectorShiftOp, Visibility, X86Op, encode_module, print_module,
};
use nanorust_jit::{ARENA_BYTES_DEFAULT, ElfModule, Engine, JitConfig, Tier};

use crate::cases::GeneratedCase;

const VERIFY_INTERP_FUEL: u64 = 50_000_000;

fn add_defined_func(module: &mut Module, name: &str, sig: Signature, linkage: Linkage, body: Body) -> FuncId {
    let id = module.declare_func(name, sig, linkage, Visibility::Default);
    module.funcs[id.index()].body = Some(body);
    id
}

fn pack_u8x16(lanes: [u8; 16]) -> u128 {
    u128::from_le_bytes(lanes)
}

fn pack_u16x8(lanes: [u16; 8]) -> u128 {
    let mut bytes = [0u8; 16];
    for (i, &v) in lanes.iter().enumerate() {
        bytes[i * 2..i * 2 + 2].copy_from_slice(&v.to_le_bytes());
    }
    u128::from_le_bytes(bytes)
}

fn pack_u32x4(lanes: [u32; 4]) -> u128 {
    let mut bytes = [0u8; 16];
    for (i, &v) in lanes.iter().enumerate() {
        bytes[i * 4..i * 4 + 4].copy_from_slice(&v.to_le_bytes());
    }
    u128::from_le_bytes(bytes)
}

fn pack_u64x2(lanes: [u64; 2]) -> u128 {
    u128::from(lanes[0]) | (u128::from(lanes[1]) << 64)
}

fn pack_f32x4(lanes: [f32; 4]) -> u128 {
    pack_u32x4(lanes.map(f32::to_bits))
}

fn pack_f64x2(lanes: [f64; 2]) -> u128 {
    pack_u64x2(lanes.map(f64::to_bits))
}

const ALL_VECTOR_OPS: &[VectorOp] = &[
    VectorOp::Add,
    VectorOp::Sub,
    VectorOp::Mul,
    VectorOp::Div,
    VectorOp::And,
    VectorOp::Or,
    VectorOp::Xor,
    VectorOp::AndNot,
    VectorOp::MinS,
    VectorOp::MaxS,
    VectorOp::MinU,
    VectorOp::MaxU,
    VectorOp::FMin,
    VectorOp::FMax,
    VectorOp::CmpEq,
    VectorOp::CmpGtS,
    VectorOp::CmpLt,
    VectorOp::CmpLe,
    VectorOp::CmpUnord,
    VectorOp::AvgU,
    VectorOp::AddSatS,
    VectorOp::AddSatU,
    VectorOp::SubSatS,
    VectorOp::SubSatU,
    VectorOp::MulHiS,
    VectorOp::MulHiU,
    VectorOp::UnpackLo,
    VectorOp::UnpackHi,
    VectorOp::PackS,
    VectorOp::PackU,
];

fn make_vector_ops_case(lanes: Lanes) -> GeneratedCase {
    let legal_ops: Vec<VectorOp> = ALL_VECTOR_OPS.iter().copied().filter(|op| op.legal(lanes)).collect();
    let mut module = Module::new();
    let sig = Signature::new(&[Type::V128, Type::V128, Type::I32], &[Type::V128]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let a = b.block_params(entry_bb)[0];
    let c = b.block_params(entry_bb)[1];
    let sel = b.block_params(entry_bb)[2];
    let blocks: Vec<_> = (0..legal_ops.len()).map(|_| b.create_block()).collect();
    let default_bb = b.create_block();
    let cases: Vec<(u128, _)> = blocks.iter().enumerate().map(|(i, &bb)| (i as u128, bb)).collect();
    b.switch(sel, &cases, default_bb);
    for (&op, &bb) in legal_ops.iter().zip(&blocks) {
        b.switch_to_block(bb);
        let r = b.vector(op, lanes, a, c);
        b.ret(&[r]);
    }
    b.switch_to_block(default_bb);
    b.ret(&[a]);
    b.seal_all_blocks();
    let name = format!("vec_ops_{lanes}");
    let entry = add_defined_func(&mut module, &name, sig, Linkage::Export, b.finish());
    let pairs: Vec<(u128, u128)> = match lanes {
        Lanes::I8x16 => vec![
            (
                pack_u8x16([0, 1, 2, 127, 128, 255, 42, 100, 200, 15, 240, 7, 8, 9, 10, 11]),
                pack_u8x16([0, 2, 1, 128, 127, 1, 42, 200, 100, 15, 20, 7, 250, 9, 100, 255]),
            ),
            (pack_u8x16([0x80; 16]), pack_u8x16([0x7f; 16])),
        ],
        Lanes::I16x8 => vec![
            (
                pack_u16x8([0, 1, 0x7fff, 0x8000, 0xffff, 300, 40000, 12345]),
                pack_u16x8([0, 2, 0x8000, 0x7fff, 1, 500, 30000, 12345]),
            ),
            (
                pack_u16x8([0xf000, 0x0100, 0x7fff, 0x8001, 17, 255, 256, 65535]),
                pack_u16x8([0x1000, 0x0100, 0x7fff, 0x8000, 3, 255, 257, 2]),
            ),
        ],
        Lanes::I32x4 => vec![
            (
                pack_u32x4([0, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff]),
                pack_u32x4([1, 0x8000_0000, 0x7fff_ffff, 0xffff_ffff]),
            ),
            (
                pack_u32x4([100, 65535, 65536, (-50i32) as u32]),
                pack_u32x4([100, 70000, (-1i32) as u32, 32768]),
            ),
        ],
        Lanes::I64x2 => vec![
            (
                pack_u64x2([0x7fff_ffff_ffff_ffff, 0x8000_0000_0000_0000]),
                pack_u64x2([0x8000_0000_0000_0000, 0x7fff_ffff_ffff_ffff]),
            ),
            (
                pack_u64x2([0x1234_5678_9abc_def0, 42]),
                pack_u64x2([0x1234_5678_9abc_def0, u64::MAX]),
            ),
        ],
        Lanes::F32x4 => vec![
            (pack_f32x4([1.5, -2.25, 0.0, 100.0]), pack_f32x4([0.5, 4.0, -3.5, 100.0])),
            (pack_f32x4([-10.5, 3.25, 7.0, -0.5]), pack_f32x4([2.0, 3.25, -1.0, 8.0])),
        ],
        Lanes::F64x2 => vec![
            (pack_f64x2([1.5, -2.25]), pack_f64x2([0.5, 4.0])),
            (pack_f64x2([-10.5, 3.25]), pack_f64x2([2.0, 3.25])),
        ],
    };
    let mut calls = Vec::new();
    for (op_idx, _) in legal_ops.iter().enumerate() {
        for &(x, y) in &pairs {
            calls.push(vec![x, y, op_idx as u128]);
        }
    }
    GeneratedCase {
        name,
        module,
        entry,
        calls,
        patch_target: None,
    }
}

fn make_vector_shift_case(lanes: Lanes) -> GeneratedCase {
    let mut module = Module::new();
    let sig = Signature::new(&[Type::V128, Type::I32, Type::I128, Type::I32], &[Type::V128]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let v = b.block_params(entry_bb)[0];
    let amt32 = b.block_params(entry_bb)[1];
    let amt128 = b.block_params(entry_bb)[2];
    let sel = b.block_params(entry_bb)[3];
    let has_sra = VectorShiftOp::ShrS.legal(lanes);
    let b0 = b.create_block();
    let b1 = b.create_block();
    let b2 = b.create_block();
    let b3 = b.create_block();
    let b4 = b.create_block();
    let b5 = b.create_block();
    let b6 = b.create_block();
    let b7 = b.create_block();
    let b8 = b.create_block();
    b.switch(sel, &[(0, b0), (1, b1), (2, b2), (3, b3), (4, b4), (5, b5), (6, b6), (7, b7)], b8);
    b.switch_to_block(b0);
    let r0 = b.vector_shift(VectorShiftOp::Shl, lanes, v, amt32);
    b.ret(&[r0]);
    b.switch_to_block(b1);
    let r1 = b.vector_shift(VectorShiftOp::ShrU, lanes, v, amt32);
    b.ret(&[r1]);
    b.switch_to_block(b2);
    let r2 = if has_sra {
        b.vector_shift(VectorShiftOp::ShrS, lanes, v, amt32)
    } else {
        b.vector_shift(VectorShiftOp::ShrU, lanes, v, amt32)
    };
    b.ret(&[r2]);
    b.switch_to_block(b3);
    let c3 = b.iconst(Type::I32, 3);
    let r3 = b.vector_shift(VectorShiftOp::Shl, lanes, v, c3);
    b.ret(&[r3]);
    b.switch_to_block(b4);
    let c4 = b.iconst(Type::I32, 5);
    let r4 = b.vector_shift(VectorShiftOp::ShrU, lanes, v, c4);
    b.ret(&[r4]);
    b.switch_to_block(b5);
    let c5 = b.iconst(Type::I32, 100);
    let r5 = b.vector_shift(VectorShiftOp::Shl, lanes, v, c5);
    b.ret(&[r5]);
    b.switch_to_block(b6);
    let c6 = b.iconst(Type::I32, 100);
    let r6 = if has_sra {
        b.vector_shift(VectorShiftOp::ShrS, lanes, v, c6)
    } else {
        b.vector_shift(VectorShiftOp::ShrU, lanes, v, c6)
    };
    b.ret(&[r6]);
    b.switch_to_block(b7);
    let r7 = b.vector_shift(VectorShiftOp::ShrU, lanes, v, amt128);
    b.ret(&[r7]);
    b.switch_to_block(b8);
    let r8 = if has_sra {
        b.vector_shift(VectorShiftOp::ShrS, lanes, v, amt128)
    } else {
        b.vector_shift(VectorShiftOp::Shl, lanes, v, amt128)
    };
    b.ret(&[r8]);
    b.seal_all_blocks();
    let name = format!("vec_shift_{lanes}");
    let entry = add_defined_func(&mut module, &name, sig, Linkage::Export, b.finish());
    let sample = pack_u64x2([0x8001_f00d_cafe_babe, 0x7fff_1234_8000_00ff]);
    let mut calls = Vec::new();
    for amt in [0u128, 1, 7, 15, 16, 31, 32, 63, 64, 99] {
        for sel_v in 0..=2u128 {
            calls.push(vec![sample, amt, 0, sel_v]);
        }
    }
    for sel_v in 3..=6u128 {
        calls.push(vec![sample, 0, 0, sel_v]);
    }
    for amt128_v in [0u128, 4, 63, 64, 1u128 << 70] {
        calls.push(vec![sample, 0, amt128_v, 7]);
        calls.push(vec![sample, 0, amt128_v, 8]);
    }
    GeneratedCase {
        name,
        module,
        entry,
        calls,
        patch_target: None,
    }
}

fn make_vector_lane_ops_case() -> GeneratedCase {
    let mut module = Module::new();
    let sig = Signature::new(&[Type::V128, Type::I64, Type::F32, Type::F64, Type::I32], &[Type::V128, Type::I64]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let v = b.block_params(entry_bb)[0];
    let s64 = b.block_params(entry_bb)[1];
    let sf32 = b.block_params(entry_bb)[2];
    let sf64 = b.block_params(entry_bb)[3];
    let sel = b.block_params(entry_bb)[4];
    let blocks: Vec<_> = (0..10).map(|_| b.create_block()).collect();
    let cases: Vec<(u128, _)> = (0..9).map(|i| (i as u128, blocks[i])).collect();
    b.switch(sel, &cases, blocks[9]);

    b.switch_to_block(blocks[0]);
    let b8 = b.cast(CastOp::Trunc, Type::I8, s64);
    let sp0 = b.splat(Lanes::I8x16, b8);
    let ex0 = b.extract_lane(Lanes::I8x16, v, 13);
    let ex0_64 = b.cast(CastOp::Zext, Type::I64, ex0);
    let ins0 = b.insert_lane(Lanes::I8x16, sp0, ex0, 7);
    b.ret(&[ins0, ex0_64]);

    b.switch_to_block(blocks[1]);
    let b16 = b.cast(CastOp::Trunc, Type::I16, s64);
    let sp1 = b.splat(Lanes::I16x8, b16);
    let ex1 = b.extract_lane(Lanes::I16x8, v, 5);
    let ex1_64 = b.cast(CastOp::Zext, Type::I64, ex1);
    let ins1 = b.insert_lane(Lanes::I16x8, sp1, ex1, 2);
    b.ret(&[ins1, ex1_64]);

    b.switch_to_block(blocks[2]);
    let b32 = b.cast(CastOp::Trunc, Type::I32, s64);
    let sp2 = b.splat(Lanes::I32x4, b32);
    let ex2 = b.extract_lane(Lanes::I32x4, v, 3);
    let ex2_64 = b.cast(CastOp::Zext, Type::I64, ex2);
    let ins2 = b.insert_lane(Lanes::I32x4, sp2, ex2, 1);
    b.ret(&[ins2, ex2_64]);

    b.switch_to_block(blocks[3]);
    let sp3 = b.splat(Lanes::I64x2, s64);
    let ex3 = b.extract_lane(Lanes::I64x2, v, 1);
    let ins3 = b.insert_lane(Lanes::I64x2, sp3, ex3, 0);
    b.ret(&[ins3, ex3]);

    b.switch_to_block(blocks[4]);
    let sp4 = b.splat(Lanes::F32x4, sf32);
    let ex4 = b.extract_lane(Lanes::F32x4, v, 2);
    let ex4_bits = b.cast(CastOp::Bitcast, Type::I32, ex4);
    let ex4_64 = b.cast(CastOp::Zext, Type::I64, ex4_bits);
    let ins4 = b.insert_lane(Lanes::F32x4, sp4, ex4, 3);
    b.ret(&[ins4, ex4_64]);

    b.switch_to_block(blocks[5]);
    let sp5 = b.splat(Lanes::F64x2, sf64);
    let ex5 = b.extract_lane(Lanes::F64x2, v, 1);
    let ex5_bits = b.cast(CastOp::Bitcast, Type::I64, ex5);
    let ins5 = b.insert_lane(Lanes::F64x2, sp5, ex5, 0);
    b.ret(&[ins5, ex5_bits]);

    b.switch_to_block(blocks[6]);
    let mm0 = b.movemask(Lanes::I8x16, v);
    let mm0_64 = b.cast(CastOp::Zext, Type::I64, mm0);
    b.ret(&[v, mm0_64]);

    b.switch_to_block(blocks[7]);
    let mm1 = b.movemask(Lanes::I32x4, v);
    let mm1_64 = b.cast(CastOp::Zext, Type::I64, mm1);
    b.ret(&[v, mm1_64]);

    b.switch_to_block(blocks[8]);
    let mm2 = b.movemask(Lanes::F32x4, v);
    let mm2_64 = b.cast(CastOp::Zext, Type::I64, mm2);
    b.ret(&[v, mm2_64]);

    b.switch_to_block(blocks[9]);
    let mm3 = b.movemask(Lanes::I64x2, v);
    let mm4 = b.movemask(Lanes::F64x2, v);
    let comb = b.binary(BinaryOp::Iadd, mm3, mm4);
    let comb64 = b.cast(CastOp::Zext, Type::I64, comb);
    b.ret(&[v, comb64]);

    b.seal_all_blocks();
    let entry = add_defined_func(&mut module, "vec_lane_ops", sig, Linkage::Export, b.finish());
    let sample = pack_u8x16([
        0x80, 0x01, 0x7f, 0xff, 0x00, 0x81, 0x42, 0x99, 0x10, 0xf0, 0x22, 0x88, 0xaa, 0x55, 0xef, 0x07,
    ]);
    let f32_bits = u128::from(3.5f32.to_bits());
    let f64_bits = u128::from((-12.25f64).to_bits());
    let mut calls = Vec::new();
    for s in 0..10u128 {
        calls.push(vec![sample, 0xdead_beef_cafe_1234, f32_bits, f64_bits, s]);
    }
    GeneratedCase {
        name: "vec_lane_ops".to_string(),
        module,
        entry,
        calls,
        patch_target: None,
    }
}

fn make_vector_shuffle_case() -> GeneratedCase {
    let mut module = Module::new();
    let sig = Signature::new(&[Type::V128, Type::V128, Type::I32], &[Type::V128]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let a = b.block_params(entry_bb)[0];
    let c = b.block_params(entry_bb)[1];
    let sel = b.block_params(entry_bb)[2];
    let masks: [[u8; 16]; 6] = [
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
        [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31],
        [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
        [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23],
        [12, 13, 14, 15, 4, 5, 6, 7, 24, 25, 26, 27, 16, 17, 18, 19],
        [31, 0, 29, 2, 27, 4, 25, 6, 23, 8, 21, 10, 19, 12, 17, 14],
    ];
    let blocks: Vec<_> = (0..masks.len()).map(|_| b.create_block()).collect();
    let cases: Vec<(u128, _)> = (0..masks.len() - 1).map(|i| (i as u128, blocks[i])).collect();
    b.switch(sel, &cases, blocks[masks.len() - 1]);
    for (mask, &bb) in masks.iter().zip(&blocks) {
        b.switch_to_block(bb);
        let r = b.shuffle(a, c, *mask);
        b.ret(&[r]);
    }
    b.seal_all_blocks();
    let entry = add_defined_func(&mut module, "vec_shuffle", sig, Linkage::Export, b.finish());
    let va = pack_u8x16([
        0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f,
    ]);
    let vb = pack_u8x16([
        0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7, 0xa8, 0xa9, 0xaa, 0xab, 0xac, 0xad, 0xae, 0xaf,
    ]);
    let calls = (0..masks.len()).map(|i| vec![va, vb, i as u128]).collect();
    GeneratedCase {
        name: "vec_shuffle".to_string(),
        module,
        entry,
        calls,
        patch_target: None,
    }
}

fn make_vector_abi_mem_case() -> GeneratedCase {
    let mut module = Module::new();
    let sum10_sig = Signature::new(&[Type::V128; 10], &[Type::V128]);
    let mut hb = FunctionBuilder::new(&sum10_sig);
    let h_bb = hb.entry_block();
    let h_params: Vec<_> = hb.block_params(h_bb).to_vec();
    let mut acc = h_params[0];
    for &p in &h_params[1..] {
        acc = hb.vector(VectorOp::Add, Lanes::I32x4, acc, p);
    }
    hb.ret(&[acc]);
    hb.seal_all_blocks();
    let sum10_id = add_defined_func(&mut module, "vec_sum10", sum10_sig, Linkage::Local, hb.finish());

    let sig = Signature::new(&[Type::V128, Type::V128, Type::I32], &[Type::V128]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let a = b.block_params(entry_bb)[0];
    let c = b.block_params(entry_bb)[1];
    let flag = b.block_params(entry_bb)[2];
    let slot = b.create_slot(32, 16);
    let ptr = b.stack_addr(slot, 0);
    b.store(MemFlags::aligned(16), a, ptr, 0);
    b.store(MemFlags::aligned(16), c, ptr, 16);
    let la = b.load(Type::V128, MemFlags::aligned(16), ptr, 0);
    let lc = b.load(Type::V128, MemFlags::aligned(16), ptr, 16);
    let chosen = b.select(flag, la, lc);
    let as_i128 = b.cast(CastOp::Bitcast, Type::I128, chosen);
    let back_v = b.cast(CastOp::Bitcast, Type::V128, as_i128);
    let k = b.iconst(Type::V128, 0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10);
    let loop_bb = b.create_block();
    let exit_bb = b.create_block();
    let p_cnt = b.append_block_param(loop_bb, Type::I32);
    let p_va = b.append_block_param(loop_bb, Type::V128);
    let p_vb = b.append_block_param(loop_bb, Type::V128);
    let four = b.iconst(Type::I32, 4);
    b.jump(loop_bb, &[four, back_v, k]);

    b.switch_to_block(loop_bb);
    let zero = b.iconst(Type::I32, 0);
    let done = b.icmp(IntCC::Eq, p_cnt, zero);
    let step_bb = b.create_block();
    b.brif(done, exit_bb, &[], step_bb, &[]);

    b.switch_to_block(step_bb);
    let one = b.iconst(Type::I32, 1);
    let next_cnt = b.binary(BinaryOp::Isub, p_cnt, one);
    let mixed = b.vector(VectorOp::Xor, Lanes::I32x4, p_va, p_vb);
    b.jump(loop_bb, &[next_cnt, p_vb, mixed]);

    b.switch_to_block(exit_bb);
    let res = b.call(sum10_id, &[p_va, p_vb, a, c, k, la, lc, back_v, p_va, p_vb], &[Type::V128])[0];
    b.ret(&[res]);
    b.seal_all_blocks();
    let entry = add_defined_func(&mut module, "vec_abi_mem", sig, Linkage::Export, b.finish());
    let v1 = pack_u32x4([1, 2, 3, 4]);
    let v2 = pack_u32x4([10, 20, 30, 40]);
    let calls = vec![vec![v1, v2, 0], vec![v1, v2, 1], vec![v2, v1, 1]];
    GeneratedCase {
        name: "vec_abi_mem".to_string(),
        module,
        entry,
        calls,
        patch_target: None,
    }
}

fn make_x86_baseline_case() -> GeneratedCase {
    let mut module = Module::new();
    let sig = Signature::new(&[Type::V128, Type::V128, Type::F64, Type::F64, Type::F64], &[Type::V128, Type::F64]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let va = b.block_params(entry_bb)[0];
    let vb = b.block_params(entry_bb)[1];
    let x = b.block_params(entry_bb)[2];
    let y = b.block_params(entry_bb)[3];
    let z = b.block_params(entry_bb)[4];
    let m = b.x86(X86Op::Pmaddwd, &[va, vb], 0);
    let s = b.x86(X86Op::Psadbw, &[va, vb], 0);
    let comb = b.vector(VectorOp::Add, Lanes::I32x4, m, s);
    let f64_out = b.x86(X86Op::Fmadd64, &[x, y, z], 0);
    let x32 = b.cast(CastOp::Fdemote, Type::F32, x);
    let y32 = b.cast(CastOp::Fdemote, Type::F32, y);
    let z32 = b.cast(CastOp::Fdemote, Type::F32, z);
    let f32_out = b.x86(X86Op::Fmadd32, &[x32, y32, z32], 0);
    let f32_up = b.cast(CastOp::Fpromote, Type::F64, f32_out);
    let total = b.binary(BinaryOp::Fadd, f64_out, f32_up);
    b.ret(&[comb, total]);
    b.seal_all_blocks();
    let entry = add_defined_func(&mut module, "x86_baseline_ops", sig, Linkage::Export, b.finish());
    let va = pack_u16x8([1, -2i16 as u16, 3, -4i16 as u16, 100, 200, 300, 400]);
    let vb = pack_u16x8([5, 6, -7i16 as u16, 8, 10, 20, 30, 40]);
    let calls = vec![
        vec![
            va,
            vb,
            u128::from(1.5f64.to_bits()),
            u128::from(2.25f64.to_bits()),
            u128::from((-0.75f64).to_bits()),
        ],
        vec![
            vb,
            va,
            u128::from((-3.0f64).to_bits()),
            u128::from(4.5f64.to_bits()),
            u128::from(10.0f64.to_bits()),
        ],
    ];
    GeneratedCase {
        name: "x86_baseline_ops".to_string(),
        module,
        entry,
        calls,
        patch_target: None,
    }
}

const ALL_RMW_OPS: &[RmwOp] = &[
    RmwOp::Xchg,
    RmwOp::Add,
    RmwOp::Sub,
    RmwOp::And,
    RmwOp::Nand,
    RmwOp::Or,
    RmwOp::Xor,
    RmwOp::Smax,
    RmwOp::Smin,
    RmwOp::Umax,
    RmwOp::Umin,
];

fn make_atomic_case(ty: Type) -> GeneratedCase {
    let mut module = Module::new();
    let second_ret = if ty == Type::I128 { Type::V128 } else { ty };
    let sig = Signature::new(&[ty, ty, ty, Type::I32], &[ty, second_ret]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let init = b.block_params(entry_bb)[0];
    let arg = b.block_params(entry_bb)[1];
    let repl = b.block_params(entry_bb)[2];
    let sel = b.block_params(entry_bb)[3];
    let slot = b.create_slot(16, 16);
    let addr = b.stack_addr(slot, 0);
    b.atomic_store(AtomicOrdering::SeqCst, init, addr);
    b.fence(AtomicOrdering::Acquire);
    b.fence(AtomicOrdering::Release);
    b.fence(AtomicOrdering::AcqRel);
    b.fence(AtomicOrdering::SeqCst);

    let rmw_blocks: Vec<_> = (0..ALL_RMW_OPS.len()).map(|_| b.create_block()).collect();
    let cas_block = b.create_block();
    let store_load_block = b.create_block();
    let mut cases: Vec<(u128, _)> = rmw_blocks.iter().enumerate().map(|(i, &bb)| (i as u128, bb)).collect();
    cases.push((ALL_RMW_OPS.len() as u128, cas_block));
    b.switch(sel, &cases, store_load_block);

    for (&op, &bb) in ALL_RMW_OPS.iter().zip(&rmw_blocks) {
        b.switch_to_block(bb);
        let old = b.atomic_rmw(op, AtomicOrdering::SeqCst, addr, arg);
        let after = b.atomic_load(ty, AtomicOrdering::SeqCst, addr);
        let second = if ty == Type::I128 {
            b.cast(CastOp::Bitcast, Type::V128, after)
        } else {
            after
        };
        b.ret(&[old, second]);
    }
    b.switch_to_block(cas_block);
    let (old, ok) = b.atomic_cas(AtomicOrdering::SeqCst, AtomicOrdering::Acquire, addr, arg, repl);
    let after = b.atomic_load(ty, AtomicOrdering::Acquire, addr);
    let ok_ext = if ty == Type::I8 { ok } else { b.cast(CastOp::Zext, ty, ok) };
    let tagged = b.binary(BinaryOp::Bxor, after, ok_ext);
    let second = if ty == Type::I128 {
        b.cast(CastOp::Bitcast, Type::V128, tagged)
    } else {
        tagged
    };
    b.ret(&[old, second]);

    b.switch_to_block(store_load_block);
    b.atomic_store(AtomicOrdering::Release, arg, addr);
    let loaded = b.atomic_load(ty, AtomicOrdering::Acquire, addr);
    b.atomic_store(AtomicOrdering::Relaxed, repl, addr);
    let loaded2 = b.atomic_load(ty, AtomicOrdering::Relaxed, addr);
    let second2 = if ty == Type::I128 {
        b.cast(CastOp::Bitcast, Type::V128, loaded2)
    } else {
        loaded2
    };
    b.ret(&[loaded, second2]);

    b.seal_all_blocks();
    let name = format!("atomic_{ty}");
    let entry = add_defined_func(&mut module, &name, sig, Linkage::Export, b.finish());
    let pairs: Vec<(u128, u128, u128)> = match ty {
        Type::I8 => vec![(10, 20, 30), (0x80, 0x7f, 0xff), (0x7f, 0x7f, 0x05)],
        Type::I16 => vec![(100, 200, 300), (0x8000, 0x7fff, 0xffff), (0x1234, 0x1234, 0x5678)],
        Type::I32 => vec![
            (1000, 2000, 3000),
            (0x8000_0000, 0x7fff_ffff, 0xffff_ffff),
            (0xdead_beef, 0xdead_beef, 0x1122_3344),
        ],
        Type::I64 => vec![
            (1000, 2000, 3000),
            (0x8000_0000_0000_0000, 0x7fff_ffff_ffff_ffff, u64::MAX as u128),
            (0x0123_4567_89ab_cdef, 0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210),
        ],
        Type::I128 => vec![
            (1000, 2000, 3000),
            (1u128 << 127, (1u128 << 127) - 1, u128::MAX),
            (
                0x0123_4567_89ab_cdef_fedc_ba98_7654_3210,
                0x0123_4567_89ab_cdef_fedc_ba98_7654_3210,
                0xaaaa_bbbb_cccc_dddd_1111_2222_3333_4444,
            ),
            (
                0x0000_0000_0000_0001_0000_0000_0000_0000,
                0x0000_0000_0000_0000_ffff_ffff_ffff_ffff,
                42,
            ),
        ],
        _ => unreachable!(),
    };
    let mut calls = Vec::new();
    for sel_v in 0..=(ALL_RMW_OPS.len() + 1) as u128 {
        for &(i, a, r) in &pairs {
            calls.push(vec![i, a, r, sel_v]);
        }
    }
    GeneratedCase {
        name,
        module,
        entry,
        calls,
        patch_target: None,
    }
}

fn make_multi_return_case() -> GeneratedCase {
    let mut module = Module::new();
    let callee_sig = Signature::new(&[Type::I64, Type::F64, Type::V128], &[Type::I64, Type::I64, Type::F64, Type::V128]);
    let mut cb = FunctionBuilder::new(&callee_sig);
    let c_entry = cb.entry_block();
    let a = cb.block_params(c_entry)[0];
    let f = cb.block_params(c_entry)[1];
    let v = cb.block_params(c_entry)[2];
    let seven = cb.iconst(Type::I64, 7);
    let a1 = cb.binary(BinaryOp::Iadd, a, seven);
    let a2 = cb.binary(BinaryOp::Imul, a, seven);
    let f2 = cb.binary(BinaryOp::Fadd, f, f);
    let v2 = cb.vector(VectorOp::Add, Lanes::I32x4, v, v);
    cb.ret(&[a1, a2, f2, v2]);
    cb.seal_all_blocks();
    let callee = add_defined_func(&mut module, "multi_ret_callee", callee_sig.clone(), Linkage::Local, cb.finish());

    let wide_sig = Signature::new(&[Type::I128, Type::F64], &[Type::I128, Type::F64, Type::F64]);
    let mut wb = FunctionBuilder::new(&wide_sig);
    let w_entry = wb.entry_block();
    let wi = wb.block_params(w_entry)[0];
    let wf = wb.block_params(w_entry)[1];
    let w_zero = wb.iconst(Type::I128, 0);
    let w_one = wb.iconst(Type::I128, 1);
    let w_sum = wb.binary(BinaryOp::Iadd, wi, w_one);
    let w_sum = wb.binary(BinaryOp::Iadd, w_sum, w_zero);
    let wf_sq = wb.binary(BinaryOp::Fmul, wf, wf);
    wb.ret(&[w_sum, wf, wf_sq]);
    wb.seal_all_blocks();
    let wide_callee = add_defined_func(&mut module, "wide_multi_ret_callee", wide_sig, Linkage::Local, wb.finish());

    let entry_sig = Signature::new(&[Type::I64, Type::F64, Type::V128], &[Type::I64, Type::I64, Type::F64, Type::V128]);
    let mut eb = FunctionBuilder::new(&entry_sig);
    let e_entry = eb.entry_block();
    let x = eb.block_params(e_entry)[0];
    let fx = eb.block_params(e_entry)[1];
    let vx = eb.block_params(e_entry)[2];
    let res = eb.call(callee, &[x, fx, vx], &[Type::I64, Type::I64, Type::F64, Type::V128]);
    let w_in = eb.cast(CastOp::Zext, Type::I128, res[0]);
    let w_res = eb.call(wide_callee, &[w_in, res[2]], &[Type::I128, Type::F64, Type::F64]);
    let w_lo = eb.cast(CastOp::Trunc, Type::I64, w_res[0]);
    let sum_i = eb.binary(BinaryOp::Iadd, w_lo, res[1]);
    let sum_f = eb.binary(BinaryOp::Fadd, w_res[1], w_res[2]);
    eb.ret(&[res[0], sum_i, sum_f, res[3]]);
    eb.seal_all_blocks();
    let entry = add_defined_func(&mut module, "multi_ret_entry", entry_sig, Linkage::Export, eb.finish());
    let calls = vec![
        vec![10, u128::from(2.5f64.to_bits()), pack_u32x4([1, 2, 3, 4])],
        vec![u64::MAX as u128 - 3, u128::from((-1.25f64).to_bits()), pack_u32x4([10, 20, 30, 40])],
    ];
    GeneratedCase {
        name: "multi_ret_4reg".to_string(),
        module,
        entry,
        calls,
        patch_target: None,
    }
}

fn make_overaligned_byval_and_preserve_most_case() -> GeneratedCase {
    let mut module = Module::new();
    let byval_sig = Signature {
        call_conv: CallConv::C,
        params: vec![
            AbiParam {
                ty: Type::Ptr,
                kind: ParamKind::ByVal { size: 32, align: 64 },
            },
            AbiParam::new(Type::I64),
        ],
        returns: vec![AbiParam::new(Type::I64)],
        variadic: None,
    };
    let mut bb = FunctionBuilder::new(&byval_sig);
    let b_entry = bb.entry_block();
    let ptr = bb.block_params(b_entry)[0];
    let extra = bb.block_params(b_entry)[1];
    let v0 = bb.load(Type::V128, MemFlags::aligned(16), ptr, 0);
    let v1 = bb.load(Type::V128, MemFlags::aligned(16), ptr, 16);
    let xored = bb.vector(VectorOp::Xor, Lanes::I64x2, v0, v1);
    let lo = bb.extract_lane(Lanes::I64x2, xored, 0);
    let hi = bb.extract_lane(Lanes::I64x2, xored, 1);
    let s0 = bb.binary(BinaryOp::Iadd, lo, hi);
    let s1 = bb.binary(BinaryOp::Iadd, s0, extra);
    bb.ret(&[s1]);
    bb.seal_all_blocks();
    let byval_fn = add_defined_func(&mut module, "byval_align64_callee", byval_sig, Linkage::Local, bb.finish());

    let pm_sig = Signature {
        call_conv: CallConv::PreserveMost,
        params: vec![AbiParam::new(Type::I64)],
        returns: vec![AbiParam::new(Type::I64)],
        variadic: None,
    };
    let mut pb = FunctionBuilder::new(&pm_sig);
    let px = pb.block_params(pb.entry_block())[0];
    let c9 = pb.iconst(Type::I64, 9);
    let pr = pb.binary(BinaryOp::Imul, px, c9);
    pb.ret(&[pr]);
    pb.seal_all_blocks();
    let pm_fn = add_defined_func(&mut module, "preserve_most_callee", pm_sig, Linkage::Local, pb.finish());

    let entry_sig = Signature::new(&[Type::V128, Type::V128, Type::I64], &[Type::I64]);
    let mut eb = FunctionBuilder::new(&entry_sig);
    let e_entry = eb.entry_block();
    let a = eb.block_params(e_entry)[0];
    let c = eb.block_params(e_entry)[1];
    let k = eb.block_params(e_entry)[2];
    let slot = eb.create_slot(32, 64);
    let addr = eb.stack_addr(slot, 0);
    eb.store(MemFlags::aligned(16), a, addr, 0);
    eb.store(MemFlags::aligned(16), c, addr, 16);
    let r0 = eb.call(byval_fn, &[addr, k], &[Type::I64])[0];
    let r1 = eb.call(pm_fn, &[r0], &[Type::I64])[0];
    eb.ret(&[r1]);
    eb.seal_all_blocks();
    let entry = add_defined_func(&mut module, "byval_pm_entry", entry_sig, Linkage::Export, eb.finish());
    let calls = vec![
        vec![pack_u64x2([11, 22]), pack_u64x2([33, 44]), 5],
        vec![pack_u64x2([0x1234, 0x5678]), pack_u64x2([0x9abc, 0xdef0]), 17],
    ];
    GeneratedCase {
        name: "byval_align64_preserve_most".to_string(),
        module,
        entry,
        calls,
        patch_target: None,
    }
}

pub fn generate_extended_cases() -> Vec<GeneratedCase> {
    vec![
        make_vector_ops_case(Lanes::I8x16),
        make_vector_ops_case(Lanes::I16x8),
        make_vector_ops_case(Lanes::I32x4),
        make_vector_ops_case(Lanes::I64x2),
        make_vector_ops_case(Lanes::F32x4),
        make_vector_ops_case(Lanes::F64x2),
        make_vector_shift_case(Lanes::I16x8),
        make_vector_shift_case(Lanes::I32x4),
        make_vector_shift_case(Lanes::I64x2),
        make_vector_lane_ops_case(),
        make_vector_shuffle_case(),
        make_vector_abi_mem_case(),
        make_x86_baseline_case(),
        make_atomic_case(Type::I8),
        make_atomic_case(Type::I16),
        make_atomic_case(Type::I32),
        make_atomic_case(Type::I64),
        make_atomic_case(Type::I128),
        make_multi_return_case(),
        make_overaligned_byval_and_preserve_most_case(),
    ]
}

fn build_linear_body(sig: &Signature, mul: u64, add: u64) -> Body {
    let mut b = FunctionBuilder::new(sig);
    let x = b.block_params(b.entry_block())[0];
    let m = b.iconst(Type::I64, u128::from(mul));
    let a = b.iconst(Type::I64, u128::from(add));
    let p = b.binary(BinaryOp::Imul, x, m);
    let r = b.binary(BinaryOp::Iadd, p, a);
    b.ret(&[r]);
    b.seal_all_blocks();
    b.finish()
}

pub fn verify_auto_tier_up() -> Result<String, String> {
    let mut module = Module::new();
    let sig = Signature::new(&[Type::I64], &[Type::I64]);
    let hot_fn = add_defined_func(&mut module, "hot_fn", sig.clone(), Linkage::Export, build_linear_body(&sig, 7, 13));
    let patch_fn = add_defined_func(&mut module, "patch_fn", sig.clone(), Linkage::Export, build_linear_body(&sig, 3, 5));

    let counter64 = module.declare_data(Data {
        name: "atomic_c64".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Zeros(8)),
    });
    let counter128 = module.declare_data(Data {
        name: "atomic_c128".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 16,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Zeros(16)),
    });
    let inc_sig = Signature::new(&[], &[Type::I64, Type::V128]);
    let mut ib = FunctionBuilder::new(&inc_sig);
    let p64 = ib.data_addr(counter64, 0);
    let p128 = ib.data_addr(counter128, 0);
    let one64 = ib.iconst(Type::I64, 1);
    let one128 = ib.iconst(Type::I128, 1);
    let old64 = ib.atomic_rmw(RmwOp::Add, AtomicOrdering::SeqCst, p64, one64);
    let old128 = ib.atomic_rmw(RmwOp::Add, AtomicOrdering::SeqCst, p128, one128);
    let old128_v = ib.cast(CastOp::Bitcast, Type::V128, old128);
    ib.ret(&[old64, old128_v]);
    ib.seal_all_blocks();
    let inc_fn = add_defined_func(&mut module, "atomic_inc", inc_sig, Linkage::Export, ib.finish());

    let cfg = JitConfig {
        arena_bytes: ARENA_BYTES_DEFAULT,
        auto_tier_up_threshold: Some(32),
    };
    let engine = Arc::new(Engine::with_config(module, BTreeMap::new(), cfg).map_err(|e| format!("auto-tier init: {e}"))?);

    for step in 0..31u64 {
        let out = engine
            .call(hot_fn, &[u128::from(step)])
            .map_err(|e| format!("hot call {step}: {e}"))?;
        let expected = u128::from(step.wrapping_mul(7).wrapping_add(13));
        if out[0] != expected {
            return Err(format!("hot_fn mismatch at call {step}"));
        }
    }
    if engine.tier(hot_fn) != Tier::Template {
        return Err(format!("expected Template before threshold, got {:?}", engine.tier(hot_fn)));
    }
    let trigger_out = engine.call(hot_fn, &[31]).map_err(|e| format!("trigger call: {e}"))?;
    if trigger_out[0] != u128::from(31u64 * 7 + 13) {
        return Err("trigger call result mismatch".to_string());
    }
    engine.wait_for_tier_up(hot_fn);
    if engine.tier(hot_fn) != Tier::Optimized {
        return Err(format!("expected Optimized after auto tier-up, got {:?}", engine.tier(hot_fn)));
    }
    if engine.call_count(hot_fn) != 32 {
        return Err(format!("expected call_count=32, got {}", engine.call_count(hot_fn)));
    }
    let post_out = engine.call(hot_fn, &[99]).map_err(|e| format!("post-tier call: {e}"))?;
    if post_out[0] != u128::from(99u64 * 7 + 13) {
        return Err("post-tier call result mismatch".to_string());
    }

    let stop = Arc::new(AtomicBool::new(false));
    let mut handles = Vec::new();
    for tid in 0..4u64 {
        let eng = Arc::clone(&engine);
        handles.push(thread::spawn(move || -> Result<(), String> {
            for iter in 0..200u64 {
                let x = tid * 1000 + iter;
                let h = eng.call(hot_fn, &[u128::from(x)]).map_err(|e| format!("t{tid} hot: {e}"))?;
                if h[0] != u128::from(x.wrapping_mul(7).wrapping_add(13)) {
                    return Err(format!("t{tid} hot mismatch at {iter}"));
                }
                let p = eng.call(patch_fn, &[u128::from(x)]).map_err(|e| format!("t{tid} patch: {e}"))?;
                let v1 = u128::from(x.wrapping_mul(3).wrapping_add(5));
                let v2 = u128::from(x.wrapping_mul(5).wrapping_add(11));
                let v3 = u128::from(x.wrapping_mul(11).wrapping_add(29));
                if p[0] != v1 && p[0] != v2 && p[0] != v3 {
                    return Err(format!("t{tid} patch corrupt value {} at {iter}", p[0]));
                }
                let _ = eng.call(inc_fn, &[]).map_err(|e| format!("t{tid} atomic: {e}"))?;
            }
            Ok(())
        }));
    }
    let patch_eng = Arc::clone(&engine);
    let patch_sig = sig.clone();
    let patch_stop = Arc::clone(&stop);
    let patcher = thread::spawn(move || -> Result<(), String> {
        let _ = patch_eng
            .patch_function(patch_fn, build_linear_body(&patch_sig, 5, 11))
            .map_err(|e| format!("patch v2: {e}"))?;
        thread::yield_now();
        let _ = patch_eng
            .patch_function(patch_fn, build_linear_body(&patch_sig, 11, 29))
            .map_err(|e| format!("patch v3: {e}"))?;
        patch_stop.store(true, Ordering::Release);
        Ok(())
    });
    for h in handles {
        h.join().map_err(|_| "worker thread panicked".to_string())??;
    }
    patcher.join().map_err(|_| "patcher thread panicked".to_string())??;
    engine.wait_for_all_tier_ups();

    let final_p = engine.call(patch_fn, &[10]).map_err(|e| format!("final patch call: {e}"))?;
    if final_p[0] != u128::from(10u64 * 11 + 29) {
        return Err(format!("expected final patched value 139, got {}", final_p[0]));
    }
    let final_inc = engine.call(inc_fn, &[]).map_err(|e| format!("final atomic call: {e}"))?;
    if final_inc[0] != 800 || final_inc[1] != 800 {
        return Err(format!("concurrent atomic mismatch: got {final_inc:?}, expected [800, 800]"));
    }
    let stats = engine.stats();
    if stats.auto_tier_ups < 2 {
        return Err(format!("expected >=2 auto_tier_ups, got {}", stats.auto_tier_ups));
    }
    Ok(format!(
        "AUTO_TIERUP_OK auto_tier_ups={} hot_patches={} concurrent_calls={} atomic_64_128=800/800",
        stats.auto_tier_ups, stats.hot_patches, stats.total_calls,
    ))
}

pub fn verify_elf_loader() -> Result<String, String> {
    let mut mod1 = Module::new();
    let str_data = mod1.declare_data(Data {
        name: "hello_ro".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 1,
        mutable: false,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: b"nanorust-elf-jit ".to_vec(),
            relocs: Vec::new(),
        }),
    });
    let rw_data = mod1.declare_data(Data {
        name: "accum_rw".to_string(),
        linkage: Linkage::Export,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: 100i64.to_le_bytes().to_vec(),
            relocs: Vec::new(),
        }),
    });
    let bss_data = mod1.declare_data(Data {
        name: "zero_bss".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Zeros(16)),
    });
    let strlen_sig = Signature::new(&[Type::Ptr], &[Type::I64]);
    let strlen_fn = mod1.declare_func("strlen", strlen_sig, Linkage::Import, Visibility::Default);

    let add_sig = Signature::new(&[Type::I64], &[Type::I64]);
    let mut ab = FunctionBuilder::new(&add_sig);
    let x = ab.block_params(ab.entry_block())[0];
    let p_rw = ab.data_addr(rw_data, 0);
    let cur = ab.load(Type::I64, MemFlags::aligned(8), p_rw, 0);
    let next = ab.binary(BinaryOp::Iadd, cur, x);
    ab.store(MemFlags::aligned(8), next, p_rw, 0);
    ab.ret(&[next]);
    ab.seal_all_blocks();
    let add_fn = add_defined_func(&mut mod1, "elf_add_global", add_sig.clone(), Linkage::Export, ab.finish());

    let fn_ptr_table = mod1.declare_data(Data {
        name: "fn_table".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: false,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: vec![0u8; 8],
            relocs: vec![Reloc {
                offset: 0,
                target: SymbolRef::Func(add_fn),
                addend: 0,
            }],
        }),
    });
    let sig_id = mod1.add_sig(add_sig.clone());
    let entry_sig = Signature::new(&[Type::I64], &[Type::I64]);
    let mut eb = FunctionBuilder::new(&entry_sig);
    let arg = eb.block_params(eb.entry_block())[0];
    let s_ptr = eb.data_addr(str_data, 0);
    let slen = eb.call(strlen_fn, &[s_ptr], &[Type::I64])[0];
    let tbl_ptr = eb.data_addr(fn_ptr_table, 0);
    let fp = eb.load(Type::Ptr, MemFlags::aligned(8), tbl_ptr, 0);
    let from_fp = eb.call_indirect(sig_id, fp, &[arg], &[Type::I64])[0];
    let bss_ptr = eb.data_addr(bss_data, 0);
    let bss_val = eb.load(Type::I64, MemFlags::aligned(8), bss_ptr, 0);
    let one = eb.iconst(Type::I64, 1);
    let bss_next = eb.binary(BinaryOp::Iadd, bss_val, one);
    eb.store(MemFlags::aligned(8), bss_next, bss_ptr, 0);
    let t0 = eb.binary(BinaryOp::Iadd, slen, from_fp);
    let out = eb.binary(BinaryOp::Iadd, t0, bss_next);
    eb.ret(&[out]);
    eb.seal_all_blocks();
    let entry_fn = add_defined_func(&mut mod1, "elf_entry", entry_sig.clone(), Linkage::Export, eb.finish());

    let obj1 = compile_module(&mod1, Target::X86_64Linux, OptLevel::Speed).map_err(|e| format!("compile obj1: {e}"))?;
    let loaded1 = ElfModule::load(&obj1).map_err(|e| format!("ElfModule::load: {e}"))?;
    let r1 = loaded1.call_i64("elf_entry", &[23]).map_err(|e| format!("elf_entry call 1: {e}"))?;
    let r2 = loaded1.call_i64("elf_entry", &[7]).map_err(|e| format!("elf_entry call 2: {e}"))?;
    if r1 != 16 + 123 + 1 || r2 != 16 + 130 + 2 {
        return Err(format!("single ELF result mismatch: r1={r1}, r2={r2}"));
    }

    let mut mod2 = Module::new();
    let ext_add = mod2.declare_func("elf_add_global", add_sig, Linkage::Import, Visibility::Default);
    let ext_rw = mod2.declare_data(Data {
        name: "accum_rw".to_string(),
        linkage: Linkage::Import,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: None,
    });
    let cross_sig = Signature::new(&[Type::I64], &[Type::I64]);
    let mut cb = FunctionBuilder::new(&cross_sig);
    let cx = cb.block_params(cb.entry_block())[0];
    let after = cb.call(ext_add, &[cx], &[Type::I64])[0];
    let p_ext = cb.data_addr(ext_rw, 0);
    let read_back = cb.load(Type::I64, MemFlags::aligned(8), p_ext, 0);
    let sum = cb.binary(BinaryOp::Iadd, after, read_back);
    cb.ret(&[sum]);
    cb.seal_all_blocks();
    let _ = add_defined_func(&mut mod2, "cross_entry", cross_sig, Linkage::Export, cb.finish());
    let obj2 = compile_module(&mod2, Target::X86_64Linux, OptLevel::Speed).map_err(|e| format!("compile obj2: {e}"))?;
    let multi = ElfModule::load_objects(&[&obj1, &obj2], &BTreeMap::new()).map_err(|e| format!("load_objects: {e}"))?;
    let cm = multi.call_i64("cross_entry", &[25]).map_err(|e| format!("cross_entry: {e}"))?;
    if cm != 250 {
        return Err(format!("multi-object ELF result mismatch: expected 250, got {cm}"));
    }

    let text_ir = print_module(&mod1);
    let bin_ir = encode_module(&mod1);
    let eng_text = Engine::from_ir_bytes(text_ir.as_bytes()).map_err(|e| format!("from_ir_bytes text: {e}"))?;
    let eng_bin = Engine::from_ir_bytes(&bin_ir).map_err(|e| format!("from_ir_bytes bin: {e}"))?;
    let mut interp = Interp::new(&mod1, BasicHost::default(), VERIFY_INTERP_FUEL).map_err(|e| format!("interp: {e:?}"))?;
    let exp_ir = interp.call(entry_fn, &[23]).map_err(|e| format!("interp call: {e:?}"))?;
    let t_res = eng_text
        .call_by_name("elf_entry", &[23])
        .map_err(|e| format!("text ir call: {e}"))?;
    let b_res = eng_bin.call_by_name("elf_entry", &[23]).map_err(|e| format!("bin ir call: {e}"))?;
    if t_res != exp_ir || b_res != exp_ir {
        return Err(format!("direct IR load mismatch: exp={exp_ir:?} text={t_res:?} bin={b_res:?}"));
    }
    let s1 = loaded1.stats();
    let s2 = multi.stats();
    Ok(format!(
        "ELF_LOADER_OK single_relocs={} multi_objects={} multi_relocs={} got={} plt={} ir_text_bin=ok",
        s1.relocs_applied, s2.objects_loaded, s2.relocs_applied, s2.got_entries, s2.plt_entries,
    ))
}
