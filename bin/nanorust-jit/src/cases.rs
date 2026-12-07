use nanorust_ir::{
    AtomicOrdering, BinaryOp, Body, CastOp, Data, DataInit, FuncId, FunctionBuilder, IntCC, Linkage, MemFlags, Module, OverflowOp, Reloc,
    RmwOp, Signature, SymbolRef, Type, UnaryOp, Value, Visibility,
};
use nanorust_sim_core::Prng;

pub struct GeneratedCase {
    pub name: String,
    pub module: Module,
    pub entry: FuncId,
    pub calls: Vec<Vec<u128>>,
    pub patch_target: Option<(FuncId, Body)>,
}

fn add_defined_func(module: &mut Module, name: &str, sig: Signature, linkage: Linkage, body: Body) -> FuncId {
    let id = module.declare_func(name, sig, linkage, Visibility::Default);
    module.funcs[id.index()].body = Some(body);
    id
}

fn scalar_types() -> [Type; 7] {
    [Type::I8, Type::I16, Type::I32, Type::I64, Type::I128, Type::F32, Type::F64]
}

fn random_value(rng: &mut Prng, ty: Type) -> u128 {
    match ty {
        Type::I8 => u128::from(rng.next_u64() & 0xff),
        Type::I16 => u128::from(rng.next_u64() & 0xffff),
        Type::I32 => u128::from(rng.next_u64() & 0xffff_ffff),
        Type::I64 => u128::from(rng.next_u64()),
        Type::I128 => u128::from(rng.next_u64()) | (u128::from(rng.next_u64()) << 64),
        Type::F32 => {
            let pool: [f32; 12] = [0.0, -0.0, 1.0, -1.0, 0.5, 1.5, 2.5, -2.5, 42.25, -137.75, 1e10, f32::NAN];
            u128::from(pool[rng.index(pool.len())].to_bits())
        }
        Type::F64 => {
            let pool: [f64; 12] = [0.0, -0.0, 1.0, -1.0, 0.5, 1.5, 2.5, -2.5, 42.25, -137.75, 1e20, f64::NAN];
            u128::from(pool[rng.index(pool.len())].to_bits())
        }
        _ => 0,
    }
}

pub fn generate_random_module(seed: u64) -> GeneratedCase {
    let mut rng = Prng::new(seed);
    let mut module = Module::new();

    let ro_bytes: Vec<u8> = (0..64)
        .map(|i| ((i as u64).wrapping_mul(37).wrapping_add(seed) & 0xff) as u8)
        .collect();
    let ro_data = module.declare_data(Data {
        name: "ro_table".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: false,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: ro_bytes,
            relocs: Vec::new(),
        }),
    });

    let rw_data = module.declare_data(Data {
        name: "rw_state".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Zeros(64)),
    });

    let tls_data = module.declare_data(Data {
        name: "tls_acc".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: true,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: 0x1234_5678_9abc_def0u64.to_le_bytes().to_vec(),
            relocs: Vec::new(),
        }),
    });

    let helper_sig = Signature::new(&[Type::I64, Type::I64], &[Type::I64]);
    let helper_sig_id = module.add_sig(helper_sig.clone());
    let helper_count = 3 + rng.index(4);
    let mut helpers = Vec::new();
    for idx in 0..helper_count {
        let mut b = FunctionBuilder::new(&helper_sig);
        let p0 = b.block_params(b.entry_block())[0];
        let p1 = b.block_params(b.entry_block())[1];
        let k = b.iconst(Type::I64, (idx as u128 + 1) * 131 + u128::from(seed & 0xff));
        let sum = b.binary(BinaryOp::Iadd, p0, p1);
        let mixed = b.binary(BinaryOp::Bxor, sum, k);
        let rot = b.iconst(Type::I64, (idx as u128 * 7 + 3) & 63);
        let r = b.binary(BinaryOp::Rotl, mixed, rot);
        b.ret(&[r]);
        b.seal_all_blocks();
        let fid = add_defined_func(
            &mut module,
            &format!("helper_{idx}"),
            helper_sig.clone(),
            Linkage::Local,
            b.finish(),
        );
        helpers.push(fid);
    }

    let vtable = module.declare_data(Data {
        name: "vtable".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: false,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: vec![0u8; 16],
            relocs: vec![
                Reloc {
                    offset: 0,
                    target: SymbolRef::Func(helpers[0]),
                    addend: 0,
                },
                Reloc {
                    offset: 8,
                    target: SymbolRef::Data(ro_data),
                    addend: 8,
                },
            ],
        }),
    });

    let param_count = 2 + rng.index(8);
    let types = scalar_types();
    let mut param_types = Vec::with_capacity(param_count);
    for _ in 0..param_count {
        param_types.push(*rng.pick(&types));
    }
    let ret_ty = *rng.pick(&[Type::I64, Type::I128, Type::F64, Type::I32]);
    let entry_sig = Signature::new(&param_types, &[ret_ty]);

    let mut b = FunctionBuilder::new(&entry_sig);
    let entry_block = b.entry_block();
    let mut vals: Vec<(Type, Value)> = param_types
        .iter()
        .enumerate()
        .map(|(i, &ty)| (ty, b.block_params(entry_block)[i]))
        .collect();

    let slot = b.create_slot(32, 8);
    let slot_ptr = b.stack_addr(slot, 0);
    let init_val = b.iconst(Type::I64, u128::from(seed ^ 0x55aa_55aa));
    b.store(MemFlags::aligned(8), init_val, slot_ptr, 0);

    let mut acc = b.iconst(Type::I64, u128::from(seed));
    for (ty, v) in &vals {
        let as_i64 = match ty {
            Type::I8 | Type::I16 | Type::I32 => b.cast(CastOp::Zext, Type::I64, *v),
            Type::I64 => *v,
            Type::I128 => b.cast(CastOp::Trunc, Type::I64, *v),
            Type::F32 => {
                let bits = b.cast(CastOp::Bitcast, Type::I32, *v);
                b.cast(CastOp::Zext, Type::I64, bits)
            }
            Type::F64 => b.cast(CastOp::Bitcast, Type::I64, *v),
            _ => b.iconst(Type::I64, 0),
        };
        acc = b.binary(BinaryOp::Iadd, acc, as_i64);
    }

    let step_count = 6 + rng.index(12);
    for _ in 0..step_count {
        let choice = rng.index(9);
        match choice {
            0 => {
                let rhs = b.iconst(Type::I64, u128::from(rng.next_u64()));
                let op = *rng.pick(&[
                    BinaryOp::Iadd,
                    BinaryOp::Isub,
                    BinaryOp::Imul,
                    BinaryOp::Band,
                    BinaryOp::Bor,
                    BinaryOp::Bxor,
                    BinaryOp::Umulhi,
                    BinaryOp::Smulhi,
                ]);
                acc = b.binary(op, acc, rhs);
            }
            1 => {
                let sh = b.iconst(Type::I64, u128::from(rng.below(63)));
                let op = *rng.pick(&[BinaryOp::Ishl, BinaryOp::Ushr, BinaryOp::Sshr, BinaryOp::Rotl, BinaryOp::Rotr]);
                acc = b.binary(op, acc, sh);
            }
            2 => {
                let op = *rng.pick(&[UnaryOp::Clz, UnaryOp::Ctz, UnaryOp::Popcnt, UnaryOp::Bswap, UnaryOp::Bitrev]);
                let u = b.unary(op, acc);
                acc = b.binary(BinaryOp::Bxor, acc, u);
            }
            3 => {
                let rhs = b.iconst(Type::I64, u128::from(rng.next_u64() | 1));
                let op = *rng.pick(&[
                    OverflowOp::Uadd,
                    OverflowOp::Sadd,
                    OverflowOp::Usub,
                    OverflowOp::Ssub,
                    OverflowOp::Umul,
                    OverflowOp::Smul,
                ]);
                let (res, ov) = b.overflow(op, acc, rhs);
                let ov64 = b.cast(CastOp::Zext, Type::I64, ov);
                acc = b.binary(BinaryOp::Iadd, res, ov64);
            }
            4 => {
                let callee = *rng.pick(&helpers);
                let rhs = b.iconst(Type::I64, u128::from(rng.next_u64() & 0xffff));
                let out = b.call(callee, &[acc, rhs], &[Type::I64]);
                acc = out[0];
            }
            5 => {
                let vt_ptr = b.data_addr(vtable, 0);
                let fn_ptr = b.load(Type::Ptr, MemFlags::aligned(8), vt_ptr, 0);
                let ro_ptr = b.load(Type::Ptr, MemFlags::aligned(8), vt_ptr, 8);
                let ro_word = b.load(Type::I64, MemFlags::aligned(8), ro_ptr, 0);
                let out = b.call_indirect(helper_sig_id, fn_ptr, &[acc, ro_word], &[Type::I64]);
                acc = out[0];
            }
            6 => {
                let rw_ptr = b.data_addr(rw_data, 0);
                b.atomic_store(AtomicOrdering::SeqCst, acc, rw_ptr);
                let prev = b.atomic_rmw(RmwOp::Add, AtomicOrdering::AcqRel, rw_ptr, acc);
                let cur = b.atomic_load(Type::I64, AtomicOrdering::Acquire, rw_ptr);
                acc = b.binary(BinaryOp::Bxor, prev, cur);
            }
            7 => {
                let tls_ptr = b.tls_addr(tls_data);
                let prev = b.load(Type::I64, MemFlags::aligned(8), tls_ptr, 0);
                let next = b.binary(BinaryOp::Iadd, prev, acc);
                b.store(MemFlags::aligned(8), next, tls_ptr, 0);
                acc = next;
            }
            _ => {
                let old = b.load(Type::I64, MemFlags::aligned(8), slot_ptr, 0);
                let cond = b.icmp(IntCC::Ult, old, acc);
                let chosen = b.select(cond, acc, old);
                b.store(MemFlags::aligned(8), chosen, slot_ptr, 0);
                acc = b.binary(BinaryOp::Bxor, chosen, old);
            }
        }
        vals.push((Type::I64, acc));
    }

    let final_val = match ret_ty {
        Type::I32 => b.cast(CastOp::Trunc, Type::I32, acc),
        Type::I64 => acc,
        Type::I128 => {
            let wide = b.cast(CastOp::Zext, Type::I128, acc);
            let k = b.iconst(Type::I128, 0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10);
            b.binary(BinaryOp::Iadd, wide, k)
        }
        Type::F64 => {
            let f = b.cast(CastOp::StoF, Type::F64, acc);
            let half = b.f64const(0.25);
            b.binary(BinaryOp::Fadd, f, half)
        }
        _ => acc,
    };
    b.ret(&[final_val]);
    b.seal_all_blocks();

    let entry = add_defined_func(&mut module, "entry", entry_sig, Linkage::Export, b.finish());

    let mut patch_b = FunctionBuilder::new(&helper_sig);
    let pp0 = patch_b.block_params(patch_b.entry_block())[0];
    let pp1 = patch_b.block_params(patch_b.entry_block())[1];
    let pk = patch_b.iconst(Type::I64, 0xfeed_face_cafe_babe);
    let ps = patch_b.binary(BinaryOp::Isub, pp0, pp1);
    let pr = patch_b.binary(BinaryOp::Bxor, ps, pk);
    patch_b.ret(&[pr]);
    patch_b.seal_all_blocks();

    let mut calls = Vec::new();
    for _ in 0..3 {
        let mut args = Vec::with_capacity(param_types.len());
        for &ty in &param_types {
            args.push(random_value(&mut rng, ty));
        }
        calls.push(args);
    }

    GeneratedCase {
        name: format!("random_seed_{seed}"),
        module,
        entry,
        calls,
        patch_target: Some((helpers[0], patch_b.finish())),
    }
}

pub fn generate_op_coverage_cases() -> Vec<GeneratedCase> {
    vec![
        make_float_binary_case(Type::F32),
        make_float_binary_case(Type::F64),
        make_float_rounding_case(Type::F32),
        make_float_rounding_case(Type::F64),
        make_mulhi_case(Type::I8),
        make_mulhi_case(Type::I16),
        make_mulhi_case(Type::I32),
        make_mulhi_case(Type::I64),
        make_mulhi_case(Type::I128),
        make_wide_mul_overflow_case(),
        make_wide_float_cast_case(Type::F32),
        make_wide_float_cast_case(Type::F64),
    ]
}

fn make_float_binary_case(ty: Type) -> GeneratedCase {
    let mut module = Module::new();
    let sig = Signature::new(&[ty, ty, Type::I32], &[ty]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let x = b.block_params(entry_bb)[0];
    let y = b.block_params(entry_bb)[1];
    let sel = b.block_params(entry_bb)[2];
    let b0 = b.create_block();
    let b1 = b.create_block();
    let b2 = b.create_block();
    let b3 = b.create_block();
    b.switch(sel, &[(0, b0), (1, b1), (2, b2)], b3);
    b.switch_to_block(b0);
    let r0 = b.binary(BinaryOp::Fmin, x, y);
    b.ret(&[r0]);
    b.switch_to_block(b1);
    let r1 = b.binary(BinaryOp::Fmax, x, y);
    b.ret(&[r1]);
    b.switch_to_block(b2);
    let r2 = b.binary(BinaryOp::Fcopysign, x, y);
    b.ret(&[r2]);
    b.switch_to_block(b3);
    let r3 = b.binary(BinaryOp::Frem, x, y);
    b.ret(&[r3]);
    b.seal_all_blocks();
    let name = if ty == Type::F32 { "float_bin_f32" } else { "float_bin_f64" };
    let entry = add_defined_func(&mut module, name, sig, Linkage::Export, b.finish());
    let pairs: &[(f64, f64)] = &[
        (3.5, 2.0),
        (-3.5, 2.0),
        (3.5, -2.0),
        (-3.5, -2.0),
        (0.0, -0.0),
        (-0.0, 0.0),
        (f64::NAN, 1.5),
        (1.5, f64::NAN),
        (f64::INFINITY, -f64::INFINITY),
    ];
    let mut calls = Vec::new();
    for &(a, c) in pairs {
        let ab = if ty == Type::F32 {
            u128::from((a as f32).to_bits())
        } else {
            u128::from(a.to_bits())
        };
        let cb = if ty == Type::F32 {
            u128::from((c as f32).to_bits())
        } else {
            u128::from(c.to_bits())
        };
        for op in 0..4u128 {
            calls.push(vec![ab, cb, op]);
        }
    }
    GeneratedCase {
        name: name.to_string(),
        module,
        entry,
        calls,
        patch_target: None,
    }
}

fn make_float_rounding_case(ty: Type) -> GeneratedCase {
    let mut module = Module::new();
    let sig = Signature::new(&[ty, Type::I32], &[ty]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let x = b.block_params(entry_bb)[0];
    let sel = b.block_params(entry_bb)[1];
    let b0 = b.create_block();
    let b1 = b.create_block();
    let b2 = b.create_block();
    let b3 = b.create_block();
    b.switch(sel, &[(0, b0), (1, b1), (2, b2)], b3);
    b.switch_to_block(b0);
    let r0 = b.unary(UnaryOp::Floor, x);
    b.ret(&[r0]);
    b.switch_to_block(b1);
    let r1 = b.unary(UnaryOp::Ceil, x);
    b.ret(&[r1]);
    b.switch_to_block(b2);
    let r2 = b.unary(UnaryOp::Ftrunc, x);
    b.ret(&[r2]);
    b.switch_to_block(b3);
    let r3 = b.unary(UnaryOp::Nearest, x);
    b.ret(&[r3]);
    b.seal_all_blocks();
    let name = if ty == Type::F32 { "float_round_f32" } else { "float_round_f64" };
    let entry = add_defined_func(&mut module, name, sig, Linkage::Export, b.finish());
    let inputs: &[f64] = &[
        0.0,
        -0.0,
        0.5,
        1.5,
        2.5,
        -0.5,
        -1.5,
        -2.5,
        3.25,
        -3.75,
        1e18,
        f64::INFINITY,
        f64::NAN,
    ];
    let mut calls = Vec::new();
    for &x in inputs {
        let xb = if ty == Type::F32 {
            u128::from((x as f32).to_bits())
        } else {
            u128::from(x.to_bits())
        };
        for op in 0..4u128 {
            calls.push(vec![xb, op]);
        }
    }
    GeneratedCase {
        name: name.to_string(),
        module,
        entry,
        calls,
        patch_target: None,
    }
}

fn make_mulhi_case(ty: Type) -> GeneratedCase {
    let mut module = Module::new();
    let sig = Signature::new(&[ty, ty, Type::I32], &[ty]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let x = b.block_params(entry_bb)[0];
    let y = b.block_params(entry_bb)[1];
    let signed = b.block_params(entry_bb)[2];
    let zero = b.iconst(Type::I32, 0);
    let is_signed = b.icmp(IntCC::Ne, signed, zero);
    let b_u = b.create_block();
    let b_s = b.create_block();
    b.brif(is_signed, b_s, &[], b_u, &[]);
    b.switch_to_block(b_u);
    let ru = b.binary(BinaryOp::Umulhi, x, y);
    b.ret(&[ru]);
    b.switch_to_block(b_s);
    let rs = b.binary(BinaryOp::Smulhi, x, y);
    b.ret(&[rs]);
    b.seal_all_blocks();
    let name = format!("mulhi_{ty:?}");
    let entry = add_defined_func(&mut module, &name, sig, Linkage::Export, b.finish());
    let mask = ty.mask();
    let high_bit = 1u128 << (ty.bits() - 1);
    let vals = [
        0u128,
        1,
        2,
        7,
        15,
        mask,
        high_bit,
        high_bit.wrapping_sub(1),
        0x1234_5678_9abc_def0_fedc_ba98_7654_3210u128 & mask,
    ];
    let mut calls = Vec::new();
    for &a in &vals {
        for &c in &[vals[2], vals[5], vals[6], vals[8]] {
            calls.push(vec![a, c, 0]);
            calls.push(vec![a, c, 1]);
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

fn make_wide_mul_overflow_case() -> GeneratedCase {
    let mut module = Module::new();
    let sig = Signature::new(&[Type::I128, Type::I128, Type::I32], &[Type::I128]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let x = b.block_params(entry_bb)[0];
    let y = b.block_params(entry_bb)[1];
    let signed = b.block_params(entry_bb)[2];
    let zero = b.iconst(Type::I32, 0);
    let is_signed = b.icmp(IntCC::Ne, signed, zero);
    let b_u = b.create_block();
    let b_s = b.create_block();
    b.brif(is_signed, b_s, &[], b_u, &[]);
    b.switch_to_block(b_u);
    let (ru, ovu) = b.overflow(OverflowOp::Umul, x, y);
    let ovu128 = b.cast(CastOp::Zext, Type::I128, ovu);
    let out_u = b.binary(BinaryOp::Bxor, ru, ovu128);
    b.ret(&[out_u]);
    b.switch_to_block(b_s);
    let (rs, ovs) = b.overflow(OverflowOp::Smul, x, y);
    let ovs128 = b.cast(CastOp::Zext, Type::I128, ovs);
    let out_s = b.binary(BinaryOp::Bxor, rs, ovs128);
    b.ret(&[out_s]);
    b.seal_all_blocks();
    let entry = add_defined_func(&mut module, "wide_mul_overflow", sig, Linkage::Export, b.finish());
    let edges: &[u128] = &[
        0,
        1,
        u128::MAX,
        (1u128 << 64) - 1,
        1u128 << 64,
        1u128 << 127,
        (1u128 << 127) - 1,
        0x0000_0000_ffff_ffff_0000_0000_ffff_ffff,
    ];
    let mut calls = Vec::new();
    for &a in edges {
        for &c in &[0u128, 1, 2, u128::MAX, 1u128 << 64, 1u128 << 127] {
            calls.push(vec![a, c, 0]);
            calls.push(vec![a, c, 1]);
        }
    }
    GeneratedCase {
        name: "wide_mul_overflow".to_string(),
        module,
        entry,
        calls,
        patch_target: None,
    }
}

fn make_wide_float_cast_case(ty: Type) -> GeneratedCase {
    let mut module = Module::new();
    let sig = Signature::new(&[Type::I128, ty, Type::I32], &[Type::I128]);
    let mut b = FunctionBuilder::new(&sig);
    let entry_bb = b.entry_block();
    let w = b.block_params(entry_bb)[0];
    let f = b.block_params(entry_bb)[1];
    let sel = b.block_params(entry_bb)[2];
    let b0 = b.create_block();
    let b1 = b.create_block();
    let b2 = b.create_block();
    let b3 = b.create_block();
    b.switch(sel, &[(0, b0), (1, b1), (2, b2)], b3);
    b.switch_to_block(b0);
    let f0 = b.cast(CastOp::UtoF, ty, w);
    let bits0 = if ty == Type::F32 {
        let i = b.cast(CastOp::Bitcast, Type::I32, f0);
        b.cast(CastOp::Zext, Type::I128, i)
    } else {
        let i = b.cast(CastOp::Bitcast, Type::I64, f0);
        b.cast(CastOp::Zext, Type::I128, i)
    };
    b.ret(&[bits0]);
    b.switch_to_block(b1);
    let f1 = b.cast(CastOp::StoF, ty, w);
    let bits1 = if ty == Type::F32 {
        let i = b.cast(CastOp::Bitcast, Type::I32, f1);
        b.cast(CastOp::Zext, Type::I128, i)
    } else {
        let i = b.cast(CastOp::Bitcast, Type::I64, f1);
        b.cast(CastOp::Zext, Type::I128, i)
    };
    b.ret(&[bits1]);
    b.switch_to_block(b2);
    let r2 = b.cast(CastOp::FtoUSat, Type::I128, f);
    b.ret(&[r2]);
    b.switch_to_block(b3);
    let r3 = b.cast(CastOp::FtoSSat, Type::I128, f);
    b.ret(&[r3]);
    b.seal_all_blocks();
    let name = if ty == Type::F32 {
        "wide_float_cast_f32"
    } else {
        "wide_float_cast_f64"
    };
    let entry = add_defined_func(&mut module, name, sig, Linkage::Export, b.finish());
    let wide_vals: &[u128] = &[0, 1, 42, u128::MAX, 1u128 << 127, (1u128 << 127) - 1, 1u128 << 100];
    let float_vals: &[f64] = &[
        0.0,
        -0.0,
        1.5,
        -1.5,
        1e20,
        -1e20,
        1e39,
        -1e39,
        f64::INFINITY,
        -f64::INFINITY,
        f64::NAN,
    ];
    let mut calls = Vec::new();
    for &wv in wide_vals {
        calls.push(vec![wv, 0, 0]);
        calls.push(vec![wv, 0, 1]);
    }
    for &fv in float_vals {
        let fb = if ty == Type::F32 {
            u128::from((fv as f32).to_bits())
        } else {
            u128::from(fv.to_bits())
        };
        calls.push(vec![0, fb, 2]);
        calls.push(vec![0, fb, 3]);
    }
    GeneratedCase {
        name: name.to_string(),
        module,
        entry,
        calls,
        patch_target: None,
    }
}
