# nanorust IR

The contract between the rustc plugin, the optimizer, the interpreter, the code generators and the simulator.

## Model

- A `Module` holds signatures (`sigN`), data objects (`dN`) and functions (`fN`), each addressed by its index. Function and data symbol names share one namespace and are unique.
- A `Function` has a name, a `Signature`, a `Linkage` (`import`, `export`, `local`, `weak`), a `Visibility` (`default`, `hidden`, `protected`) and a `Body` unless it is an import.
- A `Body` is SSA with block parameters instead of phis: flat `Vec`s of values, instructions, blocks, block calls, jump tables and stack slots addressed by `u32` handles. Variable operand lists live in one shared pool (`ValueList`). `layout` orders the blocks; the first is the entry, whose parameters are the function parameters and which no branch targets.
- Every block ends with exactly one terminator: `jump`, `brif`, `switch`, `return`, `unreachable`, `trap` or `invoke`.
- Types: `i8 i16 i32 i64 i128 f32 f64 ptr`. `ptr` is a 64-bit integer type that also takes integer arithmetic and comparisons; `bitcast` converts between `ptr` and `i64`. Booleans are `i8` 0 or 1; any non-zero condition is true.

## Semantics

- Integer arithmetic wraps. `udiv sdiv urem srem` with a zero divisor, or `sdiv srem` of MIN by -1, are undefined (the front end checks first); the interpreter traps on them.
- Shift and rotate amounts may have any integer type and are taken modulo the bit width.
- `clz ctz` of zero give the bit width. `popcnt bswap bitrev` keep the operand type.
- `*_overflow` return the wrapped result and an `i8` overflow flag.
- `fmin fmax` return the non-NaN operand when one is NaN. `frem` is C `fmod`. `nearest` rounds half to even.
- `fcvt_to_uint_sat fcvt_to_sint_sat` saturate and map NaN to 0 (Rust `as`).
- `load store` take an address, a signed byte offset and an alignment the address is known to have; `volatile` marks an access that must not be removed or merged.
- `stack_addr ssN + off` addresses a stack slot of the current frame (`slot SIZE align A`). `data_addr dN + off` and `func_addr fN` address symbols; `tls_addr dN` addresses the current thread's copy of a `tls` data object.
- `memcpy dst, src, len` (non-overlapping), `memmove`, `memset dst, byte:i8, len`.
- Atomics take orderings `relaxed acquire release acq_rel seq_cst`. `atomic_cas` returns the old value and an `i8` success flag.
- `call` takes `fN(args)` or `sigN callee(args)` for an indirect call through a `ptr`.
- `invoke` is a call with a normal and a cleanup successor. Its results are defined only on the normal edge: they may be passed as normal-edge arguments and used in blocks the normal successor dominates, and the normal successor has no other predecessor. The cleanup successor's first parameter is a `ptr` that receives the exception object; the cleanup edge's arguments fill the parameters after it. A cleanup block marked `catch` (`block7(v9: ptr) cold catch:`) catches every unwinding exception (a catch-all landing pad, what `catch_unwind` needs) instead of only running cleanup; only invoke cleanup edges may target it.
- Parameters carry ABI kinds: `zext sext` (the caller extends to 32 bits), `sret` (first parameter, hidden return pointer) `vector` (an `i64` or `i128` holding a SIMD vector's bytes, passed in the target's vector register as rustc's FnAbi does for repr(simd) values: xmm on x86-64, v/q on AArch64) and `byval(SIZE, ALIGN)` (pointer to a copy the callee owns on the stack). A `...` in a parameter list (`c (ptr, i32, ..., i64) -> (i32)`) marks a call to a C-variadic function: the parameters before it are fixed, the rest are this call's variadic arguments (`Signature::variadic` holds the fixed count; on x86-64 the caller sets al). Calling conventions: `c` is the target's C convention, `preserve_most` rustc's cold one.
- Data objects: `align N`, `mut` or `const`, optional `tls`, optional `section "NAME"` (from `#[link_section]`: `.init_array`/`.fini_array` and Mach-O `__mod_init_func`/`__mod_term_func` become constructor/destructor arrays, other names are used verbatim), then `zeros N`, or `bytes "hex"` with `relocs [OFFSET: fN|dN + ADDEND, ...]` each writing a pointer-sized absolute address, or nothing for an import.

## Text form

`print_module` and `parse_module` round-trip exactly: `print(parse(print(m))) == print(m)`, and value and block numbers survive. Comments start with `;`.

```
data d0 "msg" local default align 1 const bytes "686900"
func f0 "sum_to" export default c (i64) -> (i64) {
    ss0 = slot 8 align 8
block0(v0: i64):
    v1 = iconst.i64 0
    jump block1(v1, v1)
block1(v2: i64, v12: i64):
    v3 = icmp slt v2, v0
    brif v3, block2, block3
block2:
    v6 = iadd.i64 v12, v2
    v7 = iconst.i64 1
    v8, v9 = sadd_overflow.i64 v2, v7
    v10 = data_addr d0 + 0
    v11 = call f1(v10)
    jump block1(v8, v6)
block3 cold:
    v13 = stack_addr ss0 + 0
    store v12, [v13 + 0] align 8
    v14 = load.i64 [v13 + 0] align 8
    return v14
}
func f1 "puts" import default c (ptr) -> (i32)
```

Other forms: `fconst.f64 0x3ff0000000000000`, `select.i32 vc, va, vb`, `zext.i64 v`, `fcmp olt a, b`, `call sig0 vf(args)`, `atomic_load.i32 acquire va`, `atomic_store release vv, va`, `atomic_rmw.i64 add seq_cst va, vv`, `atomic_cas.i64 seq_cst relaxed va, ve, vr`, `fence seq_cst`, `switch v, [0: block1, 7: block2(v3)], block3`, `v4 = invoke f2(v1), block5(v4), block6`, `unreachable`, `trap`. A module-level `sig0 = c (ptr, i64 zext) -> (i32)` declares a signature for indirect calls.

## API

`FunctionBuilder::new(&sig)` builds a body (call result types are passed explicitly, so it borrows nothing from the module) with on-the-fly SSA for variables (Braun et al.): `declare_var`, `def_var`, `use_var`, `seal_block` once every predecessor is known, `finish`. `verify_module` returns a typed `VerifyError`; `parse_module` a typed `ParseError` with its line.

## Vectors

- `v128` is a 128-bit SIMD value (one xmm/q register). It loads, stores, selects, passes through block parameters and calls, and bitcasts to and from `i128`; `iconst.v128 N` gives its bits. Lane `k` of a vector holds bits `[k*w, (k+1)*w)` (little-endian lane order). Lane shapes: `i8x16 i16x8 i32x4 i64x2 f32x4 f64x2`.
- Lane-wise binary ops `vOP.LANES a, b` (both v128): `vadd vsub vmul` (wrapping, low half), `vmin_s vmin_u vmax_s vmax_u vcmpgt_s` (integer lanes), `vand vor vxor vandnot` (`vandnot a, b` = `!a & b`), `vcmpeq` (all-ones or zero per lane), `vcmplt vcmple vcmpunord vdiv vfmin vfmax` (float lanes; `vfmin a, b` = `a < b ? a : b` per lane exactly like x86 minps/minpd, likewise `vfmax` with `>`, so NaN and signed-zero ties return `b`), `vavg_u vadd_sat_s vadd_sat_u vsub_sat_s vsub_sat_u` (i8x16, i16x8), `vunpack_lo vunpack_hi` (interleave the low/high halves: a0 b0 a1 b1 ...), `vpack_s vpack_u` (lanes name the source: i16x8 -> i8x16, i32x4 -> i16x8, a's lanes then b's, signed or unsigned saturation of the signed source), `vmulhi_s vmulhi_u` (i16x8).
- `vshl vshr_u vshr_s.LANES v, amount` (i16x8, i32x4, i64x2; `vshr_s` i16x8, i32x4): the amount is any integer, read as unsigned; amounts of at least the lane width give zero (`vshr_s`: the sign).
- `splat.LANES s`, `extract_lane.LANES v, K`, `insert_lane.LANES v, s, K` (s and the extracted value have the lane type), `movemask.LANES v` -> i32 (bit k = top bit of lane k; not i16x8), `shuffle a, b, [16 byte indices]` (index < 16 selects a byte of a, 16..31 a byte of b; masks live in `Body::shuffles`).
- `x86.OP args[, IMM]`: target operations with Intel semantics: `sha256rnds2 cdgh, abef, wk`, `sha256msg1 a, b`, `sha256msg2 a, b`, `pshufb a, b`, `palignr a, b, IMM` (a is the high half), `pblendw a, b, IMM`, `pblendvb a, b, mask`, `pmaddwd`, `psadbw`, `crc32_u8/u16/u32/u64 crc:i32, data` -> i32 (CRC-32C).
- `Function::target_features` (text: `features 0x..` after the signature) is a bitset of `nanorust_ir::features`; the verifier ignores it, code generators use it to pick instructions and return Unsupported when an operation needs a feature the function lacks.
