use super::super::{FMT_ALTERNATE, FnAbi, ir_scalar};
use super::{K, Lower, Place, Repr, Ty, Tys, V};
use crate::{R, unsupported};
use nanorust_asm::{Block, Constraint, Operand, Piece};
use nanorust_ir::{BinaryOp, CastOp, IntCC, Lanes, MemFlags, Type, Value, VectorShiftOp, X86Op};

impl Lower<'_> {
    pub(super) fn try_lower_x86_simd(
        &mut self,
        name: &str,
        values: &[(V, Ty)],
        ret_ty: Ty,
        generic: Option<u32>,
        expr: u32,
    ) -> R<Option<V>> {
        let (instruction, inputs) = match name {
            "__cpuid" | "__cpuid_count" if matches!(values.len(), 1 | 2) => {
                return self.x86_register_query(values, ret_ty, false, expr).map(Some);
            }
            "_xgetbv" if values.len() == 1 && ret_ty == Tys::prim(K::U64) => {
                return self.x86_register_query(values, ret_ty, true, expr).map(Some);
            }
            "_mm_crc32_u8" | "_mm_crc32_u16" | "_mm_crc32_u32" | "_mm_crc32_u64" if values.len() == 2 => {
                let op = match name {
                    "_mm_crc32_u8" => X86Op::Crc32U8,
                    "_mm_crc32_u16" => X86Op::Crc32U16,
                    "_mm_crc32_u32" => X86Op::Crc32U32,
                    _ => X86Op::Crc32U64,
                };
                let mut crc = self.scalar(values[0].0, values[0].1)?;
                let data = self.scalar(values[1].0, values[1].1)?;
                if op == X86Op::Crc32U64 {
                    crc = self.b.cast(CastOp::Trunc, Type::I32, crc);
                }
                let mut result = self.b.x86(op, &[crc, data], 0);
                if op == X86Op::Crc32U64 {
                    result = self.b.cast(CastOp::Zext, Type::I64, result);
                }
                return Ok(Some(V::Scalar(result)));
            }
            "_mm_blendv_epi8" if values.len() == 3 => {
                let a = self.load_v128(values[0].0, values[0].1, expr)?;
                let b = self.load_v128(values[1].0, values[1].1, expr)?;
                let mask = self.load_v128(values[2].0, values[2].1, expr)?;
                let result = self.b.x86(X86Op::Pblendvb, &[a, b, mask], 0);
                return self.store_v128(result, ret_ty).map(Some);
            }
            "_mm_insert_epi32" if matches!(values.len(), 2 | 3) => {
                let index = self.x86_control_imm(expr, generic, values.get(2), 3)?;
                let vector = self.load_v128(values[0].0, values[0].1, expr)?;
                let word = self.scalar(values[1].0, values[1].1)?;
                let result = self.b.insert_lane(Lanes::I32x4, vector, word, index as u8);
                return self.store_v128(result, ret_ty).map(Some);
            }
            "_mm_slli_epi64" | "_mm_srli_epi64" | "_mm256_slli_epi16" | "_mm256_slli_epi64" | "_mm256_srli_epi64"
                if matches!(values.len(), 1 | 2) =>
            {
                let count = self.x86_control_imm(expr, generic, values.get(1), 255)?;
                let (lanes, op) = match name {
                    "_mm256_slli_epi16" => (Lanes::I16x8, VectorShiftOp::Shl),
                    "_mm_slli_epi64" | "_mm256_slli_epi64" => (Lanes::I64x2, VectorShiftOp::Shl),
                    _ => (Lanes::I64x2, VectorShiftOp::ShrU),
                };
                return self.x86_shift_lanes(values[0], lanes, op, count, ret_ty, expr).map(Some);
            }
            "_mm256_i64gather_epi64" if matches!(values.len(), 2 | 3) => {
                let scale = self.x86_control_imm(expr, generic, values.get(2), 8)?;
                if !matches!(scale, 1 | 2 | 4 | 8) {
                    return unsupported("invalid x86 gather scale", expr);
                }
                return self.x86_gather_qwords(values[0], values[1], scale, ret_ty, expr).map(Some);
            }
            "_mm256_insertf128_si256" | "_mm256_inserti128_si256" | "_mm512_inserti32x4" if matches!(values.len(), 2 | 3) => {
                let max = if name == "_mm512_inserti32x4" { 3 } else { 1 };
                let index = self.x86_control_imm(expr, generic, values.get(2), max)?;
                return self.x86_insert_i32x4(values[0], values[1], index, ret_ty, expr).map(Some);
            }
            "_mm_prefetch" if matches!(values.len(), 1 | 2) && ret_ty == Tys::UNIT => {
                let hint = self.x86_control_imm(expr, generic, values.get(1), 3)?;
                let text = match hint {
                    0 => "prefetchnta [rax]",
                    1 => "prefetcht2 [rax]",
                    2 => "prefetcht1 [rax]",
                    3 => "prefetcht0 [rax]",
                    _ => unreachable!(),
                };
                let addr = self.scalar(values[0].0, values[0].1)?;
                return self.x86_pointer_asm(text.into(), &[addr], expr).map(Some);
            }
            "_mm_aesenc_si128" if values.len() == 2 => ("aesenc xmm0, xmm1".into(), values),
            "_mm_aesenclast_si128" if values.len() == 2 => ("aesenclast xmm0, xmm1".into(), values),
            "_mm_aeskeygenassist_si128" if matches!(values.len(), 1 | 2) => {
                let imm = self.x86_control_imm(expr, generic, values.get(1), 255)?;
                (format!("aeskeygenassist xmm0, xmm0, {imm}"), &values[..1])
            }
            "_mm512_aesenc_epi128" if values.len() == 2 => ("vaesenc zmm0, zmm0, zmm1".into(), values),
            "_mm512_aesenclast_epi128" if values.len() == 2 => ("vaesenclast zmm0, zmm0, zmm1".into(), values),
            "_mm512_shuffle_epi8" if values.len() == 2 => ("vpshufb zmm0, zmm0, zmm1".into(), values),
            "_mm512_permutexvar_epi64" if values.len() == 2 => ("vpermq zmm0, zmm0, zmm1".into(), values),
            "_mm_ternarylogic_epi32" | "_mm_ternarylogic_epi64" | "_mm512_ternarylogic_epi32" | "_mm512_ternarylogic_epi64"
                if matches!(values.len(), 3 | 4) =>
            {
                let imm = self.x86_control_imm(expr, generic, values.get(3), 255)?;
                let op = match name {
                    "_mm_ternarylogic_epi32" => "vpternlogd xmm0, xmm1, xmm2",
                    "_mm_ternarylogic_epi64" => "vpternlogq xmm0, xmm1, xmm2",
                    "_mm512_ternarylogic_epi32" => "vpternlogd zmm0, zmm1, zmm2",
                    _ => "vpternlogq zmm0, zmm1, zmm2",
                };
                (format!("{op}, {imm}"), &values[..3])
            }
            _ => return Ok(None),
        };
        self.x86_vector_asm(&instruction, inputs, ret_ty, expr).map(Some)
    }

    fn x86_register_query(&mut self, values: &[(V, Ty)], ret_ty: Ty, xgetbv: bool, expr: u32) -> R<V> {
        let lay = self.lay(ret_ty)?;
        let dst = self.slot(lay.size, lay.align)?;
        let mut inputs = Vec::new();
        let mut outputs = Vec::new();
        let mut operands = Vec::new();
        let zero = V::Scalar(self.b.iconst(Type::I32, 0));
        for reg in ["eax", "ebx", "ecx", "edx"] {
            if xgetbv && reg == "ebx" {
                continue;
            }
            let index = operands.len();
            let input = match reg {
                "eax" if !xgetbv => Some(values[0].0),
                "ecx" if xgetbv => Some(values[0].0),
                "ecx" => Some(values.get(1).map_or(zero, |v| v.0)),
                _ => None,
            };
            if let Some(value) = input {
                inputs.push((index, value, Tys::U32));
            }
            let output = !xgetbv || reg != "ecx";
            if output {
                let offset = if xgetbv {
                    if reg == "eax" { 0 } else { 4 }
                } else if let Some((offset, Tys::U32)) = self.adt_field_by_name(ret_ty, reg)? {
                    offset
                } else {
                    return unsupported("cpuid result layout", expr);
                };
                outputs.push((index, Place::Mem(self.ptr_add(dst, offset), None), Tys::U32));
            }
            operands.push(Operand {
                constraint: Constraint::Explicit(reg.into()),
                input: input.is_some(),
                output,
                late: false,
                clobber_only: false,
                constant: None,
                symbol: None,
            });
        }
        let instruction = if xgetbv { "xgetbv" } else { "cpuid" };
        let block = Block {
            pieces: vec![Piece::Text(instruction.into())],
            operands,
            att_syntax: false,
            noreturn: false,
        };
        self.emit_asm_block(block, inputs, outputs, expr)?;
        self.read(Place::Mem(dst, None), ret_ty)
    }

    fn x86_shift_lanes(&mut self, input: (V, Ty), lanes: Lanes, op: VectorShiftOp, count: u32, ret_ty: Ty, expr: u32) -> R<V> {
        let src = self.spill(input.0, input.1)?;
        let src = self.place_addr(src, input.1, expr)?;
        let lay = self.lay(ret_ty)?;
        let dst = self.slot(lay.size, lay.align)?;
        let amount = self.b.iconst(Type::I32, u128::from(count));
        for offset in (0..lay.size as i32).step_by(16) {
            let v = self.b.load(Type::V128, MemFlags::aligned(16), src, offset);
            let result = self.b.vector_shift(op, lanes, v, amount);
            self.b.store(MemFlags::aligned(16), result, dst, offset);
        }
        Ok(V::Mem(dst))
    }

    fn x86_gather_qwords(&mut self, base: (V, Ty), indices: (V, Ty), scale: u32, ret_ty: Ty, expr: u32) -> R<V> {
        let base = self.scalar(base.0, base.1)?;
        let src = self.spill(indices.0, indices.1)?;
        let src = self.place_addr(src, indices.1, expr)?;
        let lay = self.lay(ret_ty)?;
        let dst = self.slot(lay.size, lay.align)?;
        let scale = self.b.iconst(Type::I64, u128::from(scale));
        for offset in [0, 8, 16, 24] {
            let index = self.b.load(Type::I64, MemFlags::aligned(8), src, offset);
            let bytes = self.b.binary(BinaryOp::Imul, index, scale);
            let delta = self.b.cast(CastOp::Bitcast, Type::Ptr, bytes);
            let addr = self.b.binary(BinaryOp::Iadd, base, delta);
            let word = self.b.load(Type::I64, MemFlags::aligned(1), addr, 0);
            self.b.store(MemFlags::aligned(8), word, dst, offset);
        }
        Ok(V::Mem(dst))
    }

    fn x86_insert_i32x4(&mut self, vector: (V, Ty), part: (V, Ty), index: u32, ret_ty: Ty, expr: u32) -> R<V> {
        let src = self.spill(vector.0, vector.1)?;
        let src = self.place_addr(src, vector.1, expr)?;
        let insert = self.load_v128(part.0, part.1, expr)?;
        let lay = self.lay(ret_ty)?;
        let dst = self.slot(lay.size, lay.align)?;
        for lane in 0..(lay.size / 16) as u32 {
            let offset = (lane * 16) as i32;
            let value = if lane == index {
                insert
            } else {
                self.b.load(Type::V128, MemFlags::aligned(16), src, offset)
            };
            self.b.store(MemFlags::aligned(16), value, dst, offset);
        }
        Ok(V::Mem(dst))
    }

    fn x86_vector_asm(&mut self, instruction: &str, inputs: &[(V, Ty)], ret_ty: Ty, expr: u32) -> R<V> {
        let lay = self.lay(ret_ty)?;
        let (mov, reg, finish) = match lay.size {
            16 => ("movdqu", "xmm", ""),
            64 => ("vmovdqu64", "zmm", "\nvzeroupper"),
            _ => return unsupported("x86 SIMD result width", expr),
        };
        let dst = self.slot(lay.size, lay.align)?;
        let mut addresses = Vec::with_capacity(inputs.len() + 1);
        addresses.push(dst);
        let mut text = String::new();
        for (index, &(value, ty)) in inputs.iter().enumerate() {
            if self.lay(ty)?.size != lay.size {
                return unsupported("x86 SIMD operand width", expr);
            }
            let place = self.spill(value, ty)?;
            addresses.push(self.place_addr(place, ty, expr)?);
            let base = X86_POINTER_REGISTERS[index + 1];
            text.push_str(&format!("{mov} {reg}{index}, [{base}]\n"));
        }
        text.push_str(&format!("{instruction}\n{mov} [rax], {reg}0{finish}"));
        self.x86_pointer_asm(text, &addresses, expr)?;
        Ok(V::Mem(dst))
    }

    fn x86_pointer_asm(&mut self, text: String, addresses: &[Value], expr: u32) -> R<V> {
        assert!(addresses.len() <= X86_POINTER_REGISTERS.len());
        let mut operands = Vec::with_capacity(addresses.len());
        let mut inputs = Vec::with_capacity(addresses.len());
        let ptr = self.world.tys.ptr(Tys::U8, false);
        for (index, &address) in addresses.iter().enumerate() {
            operands.push(Operand {
                constraint: Constraint::Explicit(X86_POINTER_REGISTERS[index].into()),
                input: true,
                output: false,
                late: false,
                clobber_only: false,
                constant: None,
                symbol: None,
            });
            inputs.push((index, V::Scalar(address), ptr));
        }
        let block = Block {
            pieces: vec![Piece::Text(text)],
            operands,
            att_syntax: false,
            noreturn: false,
        };
        self.emit_asm_block(block, inputs, Vec::new(), expr)
    }

    pub(in super::super) fn x86_integer_vector(&self, ty: Ty) -> Option<(&'static str, u64)> {
        if self.world.tys.kind(ty) != K::Adt {
            return None;
        }
        match self.world.path_small(self.world.tys.a(ty)).as_str() {
            "core::core_arch::x86::__m128i" => Some(("__m128i", 2)),
            "core::core_arch::x86::__m256i" => Some(("__m256i", 4)),
            "core::core_arch::x86::__m512i" => Some(("__m512i", 8)),
            _ => None,
        }
    }

    pub(super) fn debug_x86_integer_vector(
        &mut self,
        recv: (V, Ty),
        fmt: (V, Ty),
        (ret_ty, err): (Ty, u32),
        (name, lanes): (&str, u64),
        write_str: &FnAbi,
        expr: u32,
    ) -> R<V> {
        let Repr::Scalar(result) = self.lay(ret_ty)?.repr else {
            return unsupported("SIMD debug result", expr);
        };
        let formatter = self.world.tys.inner(fmt.1);
        let Some((options_off, options)) = self.adt_field_by_name(formatter, "options")? else {
            return unsupported("formatter options", expr);
        };
        let Some((flags_off, Tys::U32)) = self.adt_field_by_name(options, "flags")? else {
            return unsupported("formatter flags", expr);
        };
        let ptr = self.scalar(fmt.0, fmt.1)?;
        let flags = self.b.load(Type::I32, MemFlags::aligned(4), ptr, (options_off + flags_off) as i32);
        let mask = self.b.iconst(Type::I32, u128::from(FMT_ALTERNATE));
        let bit = self.b.binary(BinaryOp::Band, flags, mask);
        let pretty = self.b.icmp(IntCC::Eq, bit, mask);
        let open = self.x86_debug_text(pretty, &format!("{name}("), &format!("{name}(\n    "));
        let comma = self.x86_debug_text(pretty, ", ", ",\n    ");
        let close = self.x86_debug_text(pretty, ")", ",\n)");
        let addr = self.scalar(recv.0, recv.1)?;
        let field_ty = self.world.tys.reference(Tys::prim(K::I64), false);
        let join = self.b.create_block();
        let output = self.b.append_block_param(join, ir_scalar(result));
        for step in 0..=2 * lanes {
            let value = if step % 2 == 0 {
                let text = if step == 0 {
                    open
                } else if step == 2 * lanes {
                    close
                } else {
                    comma
                };
                self.call_args(write_str, &[fmt, text], ret_ty)?
            } else {
                let field = self.ptr_add(addr, (step / 2) * 8);
                self.debug_integer((V::Scalar(field), field_ty), fmt, ret_ty, expr)?
            };
            let scalar = self.scalar(value, ret_ty)?;
            if step == 2 * lanes {
                self.b.jump(join, &[scalar]);
                break;
            }
            let Some(failed) = self.variant_test(Place::Imm(scalar), ret_ty, err)? else {
                return unsupported("SIMD debug result has no discriminant", expr);
            };
            let next = self.b.create_block();
            self.b.brif(failed, join, &[scalar], next, &[]);
            self.b.switch_to_block(next);
        }
        self.b.switch_to_block(join);
        Ok(V::Scalar(output))
    }

    fn x86_debug_text(&mut self, pretty: Value, normal: &str, alternate: &str) -> (V, Ty) {
        let [a, b] = [normal, alternate].map(|text| {
            let data = self.data(text.as_bytes().to_vec());
            (self.b.data_addr(data, 0), self.b.iconst(Type::I64, text.len() as u128))
        });
        let ptr = self.b.select(pretty, b.0, a.0);
        let len = self.b.select(pretty, b.1, a.1);
        (V::Pair(ptr, len), self.world.tys.reference(Tys::STR, false))
    }
}

const X86_POINTER_REGISTERS: [&str; 4] = ["rax", "rcx", "rdx", "rsi"];
