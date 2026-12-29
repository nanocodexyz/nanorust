use super::ast::Stmt;
use super::expr::Gen;
use Ret::*;
use nanorust_sim_core::Prng;

pub const NEON_STREAM: u64 = 0x6e65_6f6e_5f73_696d;
pub const NEON_TYPES_PER_PROGRAM: usize = 3;
pub const NEON_FIXED_PER_TYPE: u64 = 3;
pub const NEON_STMT_PER_MILLE: u64 = 250;
pub const NEON_SWEEP_ALL_PER_MILLE: u64 = 200;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    S,
    U,
    F,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Vt {
    kind: Kind,
    bits: u32,
    lanes: u32,
}

#[derive(Clone, Copy)]
enum Ret {
    Same,
    Uns,
    Sgn,
    Wide,
    PairWide,
    Narrow,
    NarrowUns,
    NarrowDouble,
    Half,
    Double,
    Scalar,
}

struct Spec(&'static str, Ret, &'static str, u32, u32);

const D: u32 = 1;
const Q: u32 = 2;
const DQ: u32 = 3;
const L2: u32 = 4;
const ALL: u32 = 8 | 16 | 32 | 64;
const N64: u32 = 8 | 16 | 32;
const W: u32 = 16 | 32;
const WN: u32 = 16 | 32 | 64;
const F: u32 = 32 | 64;

const SPECS: &[Spec] = &[
    Spec("vadd{q}_{s}(a, b)", Same, "suf", ALL, DQ),
    Spec("vsub{q}_{s}(a, b)", Same, "suf", ALL, DQ),
    Spec("vand{q}_{s}(a, b)", Same, "su", ALL, DQ),
    Spec("vorr{q}_{s}(a, b)", Same, "su", ALL, DQ),
    Spec("veor{q}_{s}(a, b)", Same, "su", ALL, DQ),
    Spec("vbic{q}_{s}(a, b)", Same, "su", ALL, DQ),
    Spec("vorn{q}_{s}(a, b)", Same, "su", ALL, DQ),
    Spec("vqadd{q}_{s}(a, b)", Same, "su", ALL, DQ),
    Spec("vqsub{q}_{s}(a, b)", Same, "su", ALL, DQ),
    Spec("vmul{q}_{s}(a, b)", Same, "su", N64, DQ),
    Spec("vmax{q}_{s}(a, b)", Same, "su", N64, DQ),
    Spec("vmin{q}_{s}(a, b)", Same, "su", N64, DQ),
    Spec("vabd{q}_{s}(a, b)", Same, "su", N64, DQ),
    Spec("vhadd{q}_{s}(a, b)", Same, "su", N64, DQ),
    Spec("vrhadd{q}_{s}(a, b)", Same, "su", N64, DQ),
    Spec("vhsub{q}_{s}(a, b)", Same, "su", N64, DQ),
    Spec("vaba{q}_{s}(a, b, c)", Same, "su", N64, DQ),
    Spec("vmla{q}_{s}(a, b, c)", Same, "su", N64, DQ),
    Spec("vmls{q}_{s}(a, b, c)", Same, "su", N64, DQ),
    Spec("vmul{q}_{s}(a, b)", Same, "f", F, DQ),
    Spec("vdiv{q}_{s}(a, b)", Same, "f", F, DQ),
    Spec("vmax{q}_{s}(a, b)", Same, "f", F, DQ),
    Spec("vmin{q}_{s}(a, b)", Same, "f", F, DQ),
    Spec("vmaxnm{q}_{s}(a, b)", Same, "f", F, DQ),
    Spec("vminnm{q}_{s}(a, b)", Same, "f", F, DQ),
    Spec("vabd{q}_{s}(a, b)", Same, "f", F, DQ),
    Spec("vmulx{q}_{s}(a, b)", Same, "f", F, DQ),
    Spec("vrecps{q}_{s}(a, b)", Same, "f", F, DQ),
    Spec("vrsqrts{q}_{s}(a, b)", Same, "f", F, DQ),
    Spec("vpadd_{s}(a, b)", Same, "suf", N64, D),
    Spec("vpaddq_{s}(a, b)", Same, "suf", ALL, Q),
    Spec("vpmax{q}_{s}(a, b)", Same, "su", N64, DQ),
    Spec("vpmin{q}_{s}(a, b)", Same, "su", N64, DQ),
    Spec("vqdmulh{q}_{s}(a, b)", Same, "s", W, DQ),
    Spec("vqrdmulh{q}_{s}(a, b)", Same, "s", W, DQ),
    Spec("vshl{q}_{s}(a, {sb})", Same, "su", ALL, DQ),
    Spec("vqshl{q}_{s}(a, {sb})", Same, "su", ALL, DQ),
    Spec("vrshl{q}_{s}(a, {sb})", Same, "su", ALL, DQ),
    Spec("vqrshl{q}_{s}(a, {sb})", Same, "su", ALL, DQ),
    Spec("vpmax{q}_{s}(a, b)", Same, "f", F, DQ | L2),
    Spec("vpmin{q}_{s}(a, b)", Same, "f", F, DQ | L2),
    Spec("vpmaxnm{q}_{s}(a, b)", Same, "f", F, DQ | L2),
    Spec("vpminnm{q}_{s}(a, b)", Same, "f", F, DQ | L2),
    Spec("vfma{q}_{s}(a, b, c)", Same, "f", F, DQ),
    Spec("vfms{q}_{s}(a, b, c)", Same, "f", F, DQ),
    Spec("vmla{q}_{s}(a, b, c)", Same, "f", F, DQ),
    Spec("vmls{q}_{s}(a, b, c)", Same, "f", F, DQ),
    Spec("vabs{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vneg{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vsqrt{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vrnd{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vrnda{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vrndm{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vrndn{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vrndp{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vrndx{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vrndi{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vrecpe{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vrsqrte{q}_{s}(a)", Same, "f", F, DQ),
    Spec("vbsl{q}_{s}(vcgt{q}_{s}(a, c), a, b)", Same, "f", F, DQ),
    Spec("vzip1{q}_{s}(a, b)", Same, "suf", ALL, DQ | L2),
    Spec("vzip2{q}_{s}(a, b)", Same, "suf", ALL, DQ | L2),
    Spec("vuzp1{q}_{s}(a, b)", Same, "suf", ALL, DQ | L2),
    Spec("vuzp2{q}_{s}(a, b)", Same, "suf", ALL, DQ | L2),
    Spec("vtrn1{q}_{s}(a, b)", Same, "suf", ALL, DQ | L2),
    Spec("vtrn2{q}_{s}(a, b)", Same, "suf", ALL, DQ | L2),
    Spec("vext{q}_{s}::<{x}>(a, b)", Same, "suf", ALL, DQ | L2),
    Spec("vrev64{q}_{s}(a)", Same, "suf", N64, DQ),
    Spec("vrev32{q}_{s}(a)", Same, "su", 8 | 16, DQ),
    Spec("vrev16{q}_{s}(a)", Same, "su", 8, DQ),
    Spec("vbsl{q}_{s}(vcgt{q}_{s}(a, c), a, b)", Same, "su", ALL, DQ),
    Spec("vshl{q}_n_{s}::<{n0}>(a)", Same, "su", ALL, DQ),
    Spec("vshr{q}_n_{s}::<{n1}>(a)", Same, "su", ALL, DQ),
    Spec("vsra{q}_n_{s}::<{n1}>(a, b)", Same, "su", ALL, DQ),
    Spec("vrshr{q}_n_{s}::<{n1}>(a)", Same, "su", ALL, DQ),
    Spec("vrsra{q}_n_{s}::<{n1}>(a, b)", Same, "su", ALL, DQ),
    Spec("vsli{q}_n_{s}::<{n0}>(a, b)", Same, "su", ALL, DQ),
    Spec("vsri{q}_n_{s}::<{n1}>(a, b)", Same, "su", ALL, DQ),
    Spec("vqshl{q}_n_{s}::<{n0}>(a)", Same, "su", ALL, DQ),
    Spec("vqshlu{q}_n_{s}::<{n0}>(a)", Uns, "s", ALL, DQ),
    Spec("vmvn{q}_{s}(a)", Same, "su", N64, DQ),
    Spec("vneg{q}_{s}(a)", Same, "s", ALL, DQ),
    Spec("vabs{q}_{s}(a)", Same, "s", ALL, DQ),
    Spec("vqabs{q}_{s}(a)", Same, "s", ALL, DQ),
    Spec("vqneg{q}_{s}(a)", Same, "s", ALL, DQ),
    Spec("vcls{q}_{s}(a)", Same, "s", N64, DQ),
    Spec("vclz{q}_{s}(a)", Same, "su", N64, DQ),
    Spec("vcnt{q}_{s}(a)", Same, "su", 8, DQ),
    Spec("vrbit{q}_{s}(a)", Same, "su", 8, DQ),
    Spec("vdup{q}_lane{q}_{s}::<{l}>(a)", Same, "suf", ALL, DQ),
    Spec("vset{q}_lane_{s}::<{l}>(vget{q}_lane_{s}::<{l}>(b), a)", Same, "suf", ALL, DQ),
    Spec("vcopy{q}_lane{q}_{s}::<{l}, {l}>(a, b)", Same, "su", ALL, DQ),
    Spec("vmul{q}_n_{s}(a, vget{q}_lane_{s}::<{l}>(b))", Same, "su", W, DQ),
    Spec("vdup{q}_n_{s}(vget{q}_lane_{s}::<{l}>(a))", Same, "su", ALL, DQ),
    Spec("vmul{q}_n_{s}(a, vget{q}_lane_{s}::<{l}>(b))", Same, "f", F, DQ),
    Spec("vfma{q}_n_{s}(a, b, vget{q}_lane_{s}::<{l}>(c))", Same, "f", F, DQ),
    Spec("vceq{q}_{s}(a, b)", Uns, "suf", ALL, DQ),
    Spec("vcgt{q}_{s}(a, b)", Uns, "suf", ALL, DQ),
    Spec("vcge{q}_{s}(a, b)", Uns, "suf", ALL, DQ),
    Spec("vclt{q}_{s}(a, b)", Uns, "suf", ALL, DQ),
    Spec("vcle{q}_{s}(a, b)", Uns, "suf", ALL, DQ),
    Spec("vtst{q}_{s}(a, b)", Uns, "su", ALL, DQ),
    Spec("vceqz{q}_{s}(a)", Uns, "suf", ALL, DQ),
    Spec("vcgtz{q}_{s}(a)", Uns, "sf", ALL, DQ),
    Spec("vcltz{q}_{s}(a)", Uns, "sf", ALL, DQ),
    Spec("vclez{q}_{s}(a)", Uns, "sf", ALL, DQ),
    Spec("vcgez{q}_{s}(a)", Uns, "sf", ALL, DQ),
    Spec("vcagt{q}_{s}(a, b)", Uns, "f", F, DQ),
    Spec("vcage{q}_{s}(a, b)", Uns, "f", F, DQ),
    Spec("vcalt{q}_{s}(a, b)", Uns, "f", F, DQ),
    Spec("vcale{q}_{s}(a, b)", Uns, "f", F, DQ),
    Spec("vcvt{q}_{us}_{s}(a)", Uns, "f", F, DQ),
    Spec("vcvtn{q}_{us}_{s}(a)", Uns, "f", F, DQ),
    Spec("vcvtp{q}_{us}_{s}(a)", Uns, "f", F, DQ),
    Spec("vcvtm{q}_{us}_{s}(a)", Uns, "f", F, DQ),
    Spec("vcvta{q}_{us}_{s}(a)", Uns, "f", F, DQ),
    Spec("vcvt{q}_n_{us}_{s}::<{n1}>(a)", Uns, "f", F, DQ),
    Spec("vcvt{q}_{ss}_{s}(a)", Sgn, "f", F, DQ),
    Spec("vcvtn{q}_{ss}_{s}(a)", Sgn, "f", F, DQ),
    Spec("vcvtp{q}_{ss}_{s}(a)", Sgn, "f", F, DQ),
    Spec("vcvtm{q}_{ss}_{s}(a)", Sgn, "f", F, DQ),
    Spec("vcvta{q}_{ss}_{s}(a)", Sgn, "f", F, DQ),
    Spec("vcvt{q}_n_{ss}_{s}::<{n1}>(a)", Sgn, "f", F, DQ),
    Spec("vcvt{q}_{s}_{ss}(transmute(a))", Same, "f", F, DQ),
    Spec("vcvt{q}_{s}_{us}(transmute(b))", Same, "f", F, DQ),
    Spec("vcvt{q}_n_{s}_{ss}::<{n1}>(transmute(a))", Same, "f", F, DQ),
    Spec("vcvt{q}_n_{s}_{us}::<{n1}>(transmute(b))", Same, "f", F, DQ),
    Spec("vmaxv{q}_{s}(a)", Scalar, "f", F, DQ | L2),
    Spec("vminv{q}_{s}(a)", Scalar, "f", F, DQ | L2),
    Spec("vmaxnmv{q}_{s}(a)", Scalar, "f", F, DQ | L2),
    Spec("vminnmv{q}_{s}(a)", Scalar, "f", F, DQ | L2),
    Spec("vaddv{q}_{s}(a)", Scalar, "suf", ALL, DQ | L2),
    Spec("vmaxv{q}_{s}(a)", Scalar, "su", N64, DQ),
    Spec("vminv{q}_{s}(a)", Scalar, "su", N64, DQ),
    Spec("vaddlv{q}_{s}(a)", Scalar, "su", N64, DQ),
    Spec("vget{q}_lane_{s}::<{l}>(a)", Scalar, "suf", ALL, DQ),
    Spec(
        "vqadd{w}_{s}(vget{q}_lane_{s}::<{l}>(a), vget{q}_lane_{s}::<{l}>(b))",
        Scalar,
        "su",
        ALL,
        DQ,
    ),
    Spec(
        "vqsub{w}_{s}(vget{q}_lane_{s}::<{l}>(a), vget{q}_lane_{s}::<{l}>(b))",
        Scalar,
        "su",
        ALL,
        DQ,
    ),
    Spec("vmovl_{s}(a)", Wide, "su", N64, D),
    Spec("vmull_{s}(a, b)", Wide, "su", N64, D),
    Spec("vqdmull_{s}(a, b)", Wide, "s", W, D),
    Spec("vaddl_{s}(a, b)", Wide, "su", N64, D),
    Spec("vsubl_{s}(a, b)", Wide, "su", N64, D),
    Spec("vabdl_{s}(a, b)", Wide, "su", N64, D),
    Spec("vshll_n_{s}::<{n0}>(a)", Wide, "su", N64, D),
    Spec("vmlal_{s}(vmovl_{s}(c), a, b)", Wide, "su", N64, D),
    Spec("vmlsl_{s}(vmovl_{s}(c), a, b)", Wide, "su", N64, D),
    Spec("vabal_{s}(vmovl_{s}(c), a, b)", Wide, "su", N64, D),
    Spec("vaddw_{s}(vmovl_{s}(c), a)", Wide, "su", N64, D),
    Spec("vcvtns_s32_f32(vget{q}_lane_f32::<{l}>(a))", Scalar, "f", 32, DQ),
    Spec("vcvtas_u32_f32(vget{q}_lane_f32::<{l}>(a))", Scalar, "f", 32, DQ),
    Spec("vcvtms_s32_f32(vget{q}_lane_f32::<{l}>(a))", Scalar, "f", 32, DQ),
    Spec("vcvtps_u32_f32(vget{q}_lane_f32::<{l}>(a))", Scalar, "f", 32, DQ),
    Spec("vcvtns_u32_f32(vget{q}_lane_f32::<{l}>(a))", Scalar, "f", 32, DQ),
    Spec("vcvtas_s32_f32(vget{q}_lane_f32::<{l}>(a))", Scalar, "f", 32, DQ),
    Spec("vcvtms_u32_f32(vget{q}_lane_f32::<{l}>(a))", Scalar, "f", 32, DQ),
    Spec("vcvtps_s32_f32(vget{q}_lane_f32::<{l}>(a))", Scalar, "f", 32, DQ),
    Spec("vcvtnd_u64_f64(vget{q}_lane_f64::<{l}>(a))", Scalar, "f", 64, DQ),
    Spec("vcvtad_s64_f64(vget{q}_lane_f64::<{l}>(a))", Scalar, "f", 64, DQ),
    Spec("vcvtmd_s64_f64(vget{q}_lane_f64::<{l}>(a))", Scalar, "f", 64, DQ),
    Spec("vcvtmd_u64_f64(vget{q}_lane_f64::<{l}>(a))", Scalar, "f", 64, DQ),
    Spec("vcvtpd_s64_f64(vget{q}_lane_f64::<{l}>(a))", Scalar, "f", 64, DQ),
    Spec("vcvtpd_u64_f64(vget{q}_lane_f64::<{l}>(a))", Scalar, "f", 64, DQ),
    Spec("vrecpes_f32(vget{q}_lane_f32::<{l}>(a))", Scalar, "f", 32, DQ),
    Spec("vrsqrtes_f32(vget{q}_lane_f32::<{l}>(a))", Scalar, "f", 32, DQ),
    Spec("vcvtnd_s64_f64(vget{q}_lane_f64::<{l}>(a))", Scalar, "f", 64, DQ),
    Spec("vcvtad_u64_f64(vget{q}_lane_f64::<{l}>(a))", Scalar, "f", 64, DQ),
    Spec("vrecped_f64(vget{q}_lane_f64::<{l}>(a))", Scalar, "f", 64, DQ),
    Spec("vrsqrted_f64(vget{q}_lane_f64::<{l}>(a))", Scalar, "f", 64, DQ),
    Spec("vpadds_f32(a)", Scalar, "f", 32, D),
    Spec("vpmaxs_f32(a)", Scalar, "f", 32, D),
    Spec("vpminnms_f32(a)", Scalar, "f", 32, D),
    Spec("vpaddd_f64(a)", Scalar, "f", 64, Q),
    Spec("vpmaxqd_f64(a)", Scalar, "f", 64, Q),
    Spec("vpminnmqd_f64(a)", Scalar, "f", 64, Q),
    Spec("vcvt_f64_f32(a)", Wide, "f", 32, D),
    Spec("vcvt_high_f64_f32(a)", PairWide, "f", 32, Q),
    Spec("vcvt_f32_f64(a)", Narrow, "f", 64, Q),
    Spec("vcvtx_f32_f64(a)", Narrow, "f", 64, Q),
    Spec("vcombine_{s}(a, b)", Double, "suf", ALL, D),
    Spec("vmovn_{s}(a)", Narrow, "su", WN, Q),
    Spec("vqmovn_{s}(a)", Narrow, "su", WN, Q),
    Spec("vqmovun_{s}(a)", NarrowUns, "s", WN, Q),
    Spec("vshrn_n_{s}::<{nh}>(a)", Narrow, "su", WN, Q),
    Spec("vqshrn_n_{s}::<{nh}>(a)", Narrow, "su", WN, Q),
    Spec("vrshrn_n_{s}::<{nh}>(a)", Narrow, "su", WN, Q),
    Spec("vqrshrn_n_{s}::<{nh}>(a)", Narrow, "su", WN, Q),
    Spec("vqshrun_n_{s}::<{nh}>(a)", NarrowUns, "s", WN, Q),
    Spec("vqrshrun_n_{s}::<{nh}>(a)", NarrowUns, "s", WN, Q),
    Spec("vaddhn_{s}(a, b)", Narrow, "su", WN, Q),
    Spec("vsubhn_{s}(a, b)", Narrow, "su", WN, Q),
    Spec("vraddhn_{s}(a, b)", Narrow, "su", WN, Q),
    Spec("vrsubhn_{s}(a, b)", Narrow, "su", WN, Q),
    Spec("vshrn_high_n_{s}::<{nh}>(vmovn_{s}(b), a)", NarrowDouble, "su", WN, Q),
    Spec("vget_low_{s}(a)", Half, "suf", ALL, Q),
    Spec("vget_high_{s}(a)", Half, "suf", ALL, Q),
    Spec("vpaddl{q}_{s}(a)", PairWide, "su", N64, DQ),
    Spec("vpadal{q}_{s}(vpaddl{q}_{s}(c), a)", PairWide, "su", N64, DQ),
    Spec("vmull_high_{s}(a, b)", PairWide, "su", N64, Q),
    Spec("vmovl_high_{s}(a)", PairWide, "su", N64, Q),
    Spec("vmlal_high_{s}(vpaddlq_{s}(c), a, b)", PairWide, "su", N64, Q),
    Spec("vqtbl1q_{s}(a, {ub})", Same, "su", 8, Q),
    Spec("vqtbx1q_{s}(c, a, {ub})", Same, "su", 8, Q),
    Spec("vqtbl2q_u8(uint8x16x2_t(a, c), b)", Same, "u", 8, Q),
    Spec("vqtbl1_{s}(vcombine_{s}(a, c), {ub})", Same, "su", 8, D),
    Spec("vtbl1_{s}(a, b)", Same, "su", 8, D),
    Spec("vtbx1_{s}(c, a, b)", Same, "su", 8, D),
    Spec(
        "{ let m = [vget{q}_lane_{s}::<{l}>(a), vget{q}_lane_{s}::<{l}>(b)]; vld1{q}_dup_{s}(m.as_ptr().add(1)) }",
        Same,
        "su",
        ALL,
        DQ,
    ),
    Spec(
        "{ let mut m = [0 as {e}; {ll}]; vst2{q}_{s}(m.as_mut_ptr(), {tn}x2_t(a, b)); veor{q}_{s}(vld1{q}_{s}(m.as_ptr()), vshl{q}_n_{s}::<1>(vld1{q}_{s}(m.as_ptr().add({lanes})))) }",
        Same,
        "su",
        N64,
        DQ,
    ),
    Spec(
        "{ let mut m = [0 as {e}; {ll}]; vst1{q}_{s}(m.as_mut_ptr(), a); vst1{q}_{s}(m.as_mut_ptr().add({lanes}), b); let r = vld2{q}_{s}(m.as_ptr()); vsub{q}_{s}(r.0, vshl{q}_n_{s}::<1>(r.1)) }",
        Same,
        "su",
        N64,
        DQ,
    ),
    Spec(
        "{ let mut m = [0 as {e}; {l3}]; vst3{q}_{s}(m.as_mut_ptr(), {tn}x3_t(a, b, c)); veor{q}_{s}(vld1{q}_{s}(m.as_ptr().add(1)), vld1{q}_{s}(m.as_ptr().add({ll}))) }",
        Same,
        "su",
        N64,
        DQ,
    ),
    Spec(
        "{ let mut m = [0 as {e}; {l4}]; vst4{q}_{s}(m.as_mut_ptr(), {tn}x4_t(a, b, c, a)); veor{q}_{s}(vld1{q}_{s}(m.as_ptr().add(3)), vld1{q}_{s}(m.as_ptr().add({l3}))) }",
        Same,
        "su",
        N64,
        DQ,
    ),
    Spec(
        "{ let mut m = [0 as {e}; {l3}]; vst1{q}_{s}_x3(m.as_mut_ptr(), {tn}x3_t(c, a, b)); veor{q}_{s}(vld1{q}_{s}(m.as_ptr().add(1)), vld1{q}_{s}(m.as_ptr().add({ll}))) }",
        Same,
        "su",
        N64,
        DQ,
    ),
    Spec(
        "{ let mut m = [0 as {e}; {l3}]; vst1{q}_{s}(m.as_mut_ptr(), a); vst1{q}_{s}(m.as_mut_ptr().add({lanes}), b); vst1{q}_{s}(m.as_mut_ptr().add({ll}), c); let r = vld3{q}_{s}(m.as_ptr()); vsub{q}_{s}(veor{q}_{s}(r.0, r.2), r.1) }",
        Same,
        "su",
        N64,
        DQ,
    ),
    Spec(
        "{ let mut m = [0 as {e}; {ll}]; vst1{q}_{s}(m.as_mut_ptr(), b); vst1{q}_{s}(m.as_mut_ptr().add({lanes}), a); let r = vld1{q}_{s}_x2(m.as_ptr()); vsub{q}_{s}(r.0, vshl{q}_n_{s}::<1>(r.1)) }",
        Same,
        "su",
        N64,
        DQ,
    ),
];

const F32_SPECIALS: [u32; 16] = [
    0x7fc0_0000,
    0xffc0_0000,
    0,
    0x8000_0000,
    0x7f80_0000,
    0xff80_0000,
    1,
    0x007f_ffff,
    1.5f32.to_bits(),
    (-2.5f32).to_bits(),
    0.5f32.to_bits(),
    2147483648.0f32.to_bits(),
    (-3.0e9f32).to_bits(),
    4294967296.0f32.to_bits(),
    f32::MAX.to_bits(),
    (-0.5f32).to_bits(),
];

const F64_SPECIALS: [u64; 16] = [
    0x7ff8_0000_0000_0000,
    0xfff8_0000_0000_0000,
    0,
    0x8000_0000_0000_0000,
    0x7ff0_0000_0000_0000,
    0xfff0_0000_0000_0000,
    1,
    0x000f_ffff_ffff_ffff,
    1.5f64.to_bits(),
    (-2.5f64).to_bits(),
    0.5f64.to_bits(),
    9223372036854775808.0f64.to_bits(),
    (-1.0e19f64).to_bits(),
    18446744073709551616.0f64.to_bits(),
    f64::MAX.to_bits(),
    (-0.5f64).to_bits(),
];

struct Arm {
    text: String,
    ret: Option<Vt>,
}

struct Family {
    vt: Vt,
    same: Vec<Arm>,
    other: Vec<Arm>,
}

impl Kind {
    fn letter(self) -> &'static str {
        match self {
            Kind::S => "s",
            Kind::U => "u",
            Kind::F => "f",
        }
    }
}

impl Vt {
    const fn new(kind: Kind, bits: u32, lanes: u32) -> Vt {
        Vt { kind, bits, lanes }
    }

    fn quad(self) -> bool {
        self.bits * self.lanes == 128
    }

    fn stem(self) -> String {
        let prefix = match self.kind {
            Kind::S => "int",
            Kind::U => "uint",
            Kind::F => "float",
        };
        format!("{prefix}{}x{}", self.bits, self.lanes)
    }

    fn name(self) -> String {
        format!("{}_t", self.stem())
    }

    fn suffix(self) -> String {
        format!("{}{}", self.kind.letter(), self.bits)
    }

    fn element(self) -> String {
        let prefix = match self.kind {
            Kind::S => "i",
            Kind::U => "u",
            Kind::F => "f",
        };
        format!("{prefix}{}", self.bits)
    }

    fn with(self, kind: Kind) -> Vt {
        Vt { kind, ..self }
    }

    fn result(self, ret: Ret) -> Option<Vt> {
        let Vt { kind, bits, lanes } = self;
        match ret {
            Same => Some(self),
            Uns => Some(self.with(Kind::U)),
            Sgn => Some(self.with(Kind::S)),
            Wide => Some(Vt::new(kind, bits * 2, lanes)),
            PairWide => Some(Vt::new(kind, bits * 2, lanes / 2)),
            Narrow => Some(Vt::new(kind, bits / 2, lanes)),
            NarrowUns => Some(Vt::new(Kind::U, bits / 2, lanes)),
            NarrowDouble => Some(Vt::new(kind, bits / 2, lanes * 2)),
            Half => Some(Vt::new(kind, bits, lanes / 2)),
            Double => Some(Vt::new(kind, bits, lanes * 2)),
            Scalar => None,
        }
    }
}

const TYPES: [Vt; 20] = [
    Vt::new(Kind::S, 8, 8),
    Vt::new(Kind::U, 8, 8),
    Vt::new(Kind::S, 16, 4),
    Vt::new(Kind::U, 16, 4),
    Vt::new(Kind::S, 32, 2),
    Vt::new(Kind::U, 32, 2),
    Vt::new(Kind::S, 64, 1),
    Vt::new(Kind::U, 64, 1),
    Vt::new(Kind::S, 8, 16),
    Vt::new(Kind::U, 8, 16),
    Vt::new(Kind::S, 16, 8),
    Vt::new(Kind::U, 16, 8),
    Vt::new(Kind::S, 32, 4),
    Vt::new(Kind::U, 32, 4),
    Vt::new(Kind::S, 64, 2),
    Vt::new(Kind::U, 64, 2),
    Vt::new(Kind::F, 32, 4),
    Vt::new(Kind::F, 64, 2),
    Vt::new(Kind::F, 32, 2),
    Vt::new(Kind::F, 64, 1),
];

fn expand(prng: &mut Prng, vt: Vt, pattern: &str) -> String {
    let q = if vt.quad() { "q" } else { "" };
    let suffix = vt.suffix();
    let signed = vt.with(Kind::S).suffix();
    let unsigned = vt.with(Kind::U).suffix();
    let bits = u64::from(vt.bits);
    let lanes = u64::from(vt.lanes);
    let mut out = String::new();
    let mut rest = pattern;
    while let Some(open) = rest.find('{') {
        let close = open + rest[open..].find('}').expect("placeholder closes");
        let value = match &rest[open + 1..close] {
            "q" => q.to_string(),
            "s" => suffix.clone(),
            "ss" => signed.clone(),
            "us" => unsigned.clone(),
            "e" => vt.element(),
            "w" => ["b", "h", "s", "d"][vt.bits.trailing_zeros() as usize - 3].to_string(),
            "tn" => vt.stem(),
            "lanes" => lanes.to_string(),
            "ll" => (lanes * 2).to_string(),
            "l3" => (lanes * 3).to_string(),
            "l4" => (lanes * 4).to_string(),
            "sb" if vt.kind == Kind::S => "b".to_string(),
            "sb" => format!("vreinterpret{q}_{signed}_{suffix}(b)"),
            "ub" if vt.kind == Kind::U => "b".to_string(),
            "ub" => format!("vreinterpret{q}_{unsigned}_{suffix}(b)"),
            "l" => prng.below(lanes).to_string(),
            "x" => prng.between(1, lanes - 1).to_string(),
            "n0" => prng.below(bits).to_string(),
            "n1" => prng.between(1, bits).to_string(),
            "nh" => prng.between(1, bits / 2).to_string(),
            _ => {
                out.push_str(&rest[..=open]);
                rest = &rest[open + 1..];
                continue;
            }
        };
        out.push_str(&rest[..open]);
        out.push_str(&value);
        rest = &rest[close + 1..];
    }
    out.push_str(rest);
    out
}

fn family(prng: &mut Prng, vt: Vt) -> Family {
    let shape = if vt.quad() { Q } else { D };
    let mut same = Vec::new();
    let mut other = Vec::new();
    for Spec(pattern, ret, kinds, bits, flags) in SPECS {
        if !kinds.contains(vt.kind.letter()) || bits & vt.bits == 0 || flags & shape == 0 {
            continue;
        }
        if flags & L2 != 0 && vt.lanes < 2 {
            continue;
        }
        let text = expand(prng, vt, pattern);
        let ret = vt.result(*ret);
        if ret == Some(vt) {
            same.push(Arm { text, ret });
        } else {
            other.push(Arm { text, ret });
        }
    }
    Family { vt, same, other }
}

fn folded(arm: &Arm) -> String {
    match arm.ret {
        Some(vt) => format!("fold_{}({})", vt.stem(), arm.text),
        None => format!("({}).hsh()", arm.text),
    }
}

fn lane_literal(prng: &mut Prng, vt: Vt) -> u64 {
    if vt.kind == Kind::F {
        let index = prng.index(16);
        return if vt.bits == 32 {
            u64::from(F32_SPECIALS[index])
        } else {
            F64_SPECIALS[index]
        };
    }
    let mask = u64::MAX >> (64 - vt.bits);
    let top = 1u64 << (vt.bits - 1);
    match prng.below(8) {
        0 => 0,
        1 => 1,
        2 => mask,
        3 => top,
        4 => top - 1,
        5 => top | 1,
        _ => prng.next_u64() & mask,
    }
}

fn hex_list(values: impl IntoIterator<Item = u64>) -> String {
    let items: Vec<String> = values.into_iter().map(|value| format!("{value:#x}")).collect();
    items.join(", ")
}

fn literal(prng: &mut Prng, vt: Vt, opaque: bool) -> String {
    let array = format!("[{}]", hex_list((0..vt.lanes).map(|_| lane_literal(prng, vt))));
    let source = if opaque { format!("core::hint::black_box({array})") } else { array };
    format!("transmute::<[u{}; {}], {}>({source})", vt.bits, vt.lanes, vt.name())
}

fn builder(vt: Vt, word: &str) -> String {
    let name = vt.name();
    match (vt.kind, vt.quad()) {
        (Kind::F, _) => format!(
            "transmute::<[u{bits}; {lanes}], {name}>(core::array::from_fn(|i| lane{bits}({word}, i as u32)))",
            bits = vt.bits,
            lanes = vt.lanes
        ),
        (_, false) => format!("transmute::<u64, {name}>({word})"),
        (_, true) => format!("transmute::<[u64; 2], {name}>([{word}, mix({word}, {})])", vt.bits),
    }
}

fn passes(vt: Vt) -> String {
    if vt.kind == Kind::F {
        return "[(x, y, z), (x, x, y), (y, z, x)]".to_string();
    }
    let top = match vt.bits {
        8 => "0x8080_8080_8080_8080u64",
        16 => "0x8000_8000_8000_8000u64",
        32 => "0x8000_0000_8000_0000u64",
        _ => "0x8000_0000_0000_0000u64",
    };
    format!("[(x, y, z), (edge(x), edge(y), z), (x, x, edge(z)), (x & {top}, y & {top}, z), (edge(y) ^ {top}, x, y)]")
}

fn result_types(families: &[Family]) -> Vec<Vt> {
    let mut types: Vec<Vt> = Vec::new();
    for family in families {
        for vt in std::iter::once(family.vt).chain(family.same.iter().chain(family.other.iter()).filter_map(|arm| arm.ret)) {
            if !types.contains(&vt) {
                types.push(vt);
            }
        }
    }
    types
}

fn specials_text() -> String {
    format!(
        r#"    const F32S: [u32; 16] = [{}];
    const F64S: [u64; 16] = [{}];

    fn lane32(x: u64, i: u32) -> u32 {{
        let n = x.rotate_right(i * 11 + 3);
        if n & 3 != 0 {{ F32S[(n >> 2 & 15) as usize] }} else {{ (((n >> 6) as i16 as f32) / 8.0).to_bits() }}
    }}

    fn lane64(x: u64, i: u32) -> u64 {{
        let n = x.rotate_right(i * 23 + 5);
        if n & 3 != 0 {{ F64S[(n >> 2 & 15) as usize] }} else {{ (((n >> 6) as i16 as f64) / 8.0).to_bits() }}
    }}

    fn edge(v: u64) -> u64 {{
        ((v >> 7) & 0x0101_0101_0101_0101).wrapping_mul(0xff)
    }}

"#,
        hex_list(F32_SPECIALS.map(u64::from)),
        hex_list(F64_SPECIALS)
    )
}

fn module(prng: &mut Prng, types: &[Vt]) -> String {
    let families: Vec<Family> = types.iter().map(|vt| family(prng, *vt)).collect();
    let mut out = format!(
        "#[cfg(target_arch = \"aarch64\")]\npub mod vn {{\n    use super::*;\n    use core::arch::aarch64::*;\n    use core::mem::transmute;\n\n    pub const SELECTORS: u64 = {};\n\n",
        types.len() * 2
    );
    out.push_str(&specials_text());
    for vt in result_types(&families) {
        out.push_str(&format!(
            "    fn fold_{stem}(v: {name}) -> u64 {{\n        let lanes: [{element}; {lanes}] = unsafe {{ transmute(v) }};\n        g_fold(&lanes, {lanes})\n    }}\n\n",
            stem = vt.stem(),
            name = vt.name(),
            element = vt.element(),
            lanes = vt.lanes
        ));
    }
    let mut selectors = Vec::new();
    for family in &families {
        let vt = family.vt;
        let (stem, name) = (vt.stem(), vt.name());
        out.push_str(&format!(
            "    #[inline(never)]\n    fn same_{stem}(k: u32, a: {name}, b: {name}, c: {name}) -> {name} {{\n        unsafe {{\n            match k {{\n"
        ));
        for (index, arm) in family.same.iter().enumerate() {
            out.push_str(&format!("                {index} => {},\n", arm.text));
        }
        out.push_str("                _ => a,\n            }\n        }\n    }\n\n");
        out.push_str(&format!(
            "    #[inline(never)]\n    fn other_{stem}(k: u32, a: {name}, b: {name}, c: {name}) -> u64 {{\n        unsafe {{\n            match k {{\n"
        ));
        for (index, arm) in family.other.iter().enumerate() {
            out.push_str(&format!("                {index} => {},\n", folded(arm)));
        }
        out.push_str("                _ => 0,\n            }\n        }\n    }\n\n");
        out.push_str(&format!(
            "    #[inline(never)]\n    fn spill_{stem}(n: u8, v0: {name}, v1: {name}, v2: {name}, v3: {name}, w: u64, v4: {name}, v5: {name}, v6: {name}, v7: {name}, v8: {name}, v9: {name}) -> {name} {{\n        match (n as u64 ^ w) % 10 {{\n            0 => v0,\n            1 => v1,\n            2 => v2,\n            3 => v3,\n            4 => v4,\n            5 => v5,\n            6 => v6,\n            7 => v7,\n            8 => v8,\n            _ => v9,\n        }}\n    }}\n\n"
        ));
        out.push_str(&format!(
            "    pub fn sweep_{stem}(x: u64, y: u64, z: u64) -> u64 {{\n        let mut acc = 0u64;\n        for (p, q, r) in {passes} {{\n            let (a, b, c) = unsafe {{ ({a}, {b}, {c}) }};\n            let d = same_{stem}(0, c, b, a);\n            acc = mix(acc, fold_{stem}(spill_{stem}(p as u8, a, b, c, d, q, d, c, b, a, d, c)));\n            for k in 0..{same}u32 {{\n                acc = mix(acc, fold_{stem}(same_{stem}(k, a, b, c)));\n            }}\n            for k in 0..{other}u32 {{\n                acc = mix(acc, other_{stem}(k, a, b, c));\n            }}\n        }}\n        acc\n    }}\n\n",
            passes = passes(vt),
            a = builder(vt, "p"),
            b = builder(vt, "q"),
            c = builder(vt, "r"),
            same = family.same.len(),
            other = family.other.len()
        ));
        selectors.push(format!("sweep_{stem}(x, y, z)"));
        out.push_str(&format!("    pub fn fixed_{stem}() -> u64 {{\n        let mut acc = 0u64;\n"));
        let arms: Vec<&Arm> = family.same.iter().chain(&family.other).collect();
        for _ in 0..NEON_FIXED_PER_TYPE {
            let arm = arms[prng.index(arms.len())];
            let opaque = prng.chance(500);
            let (a, b, c) = (literal(prng, vt, opaque), literal(prng, vt, opaque), literal(prng, vt, opaque));
            out.push_str(&format!(
                "        acc = mix(acc, unsafe {{\n            let (a, b, c) = ({a}, {b}, {c});\n            {}\n        }});\n",
                folded(arm)
            ));
        }
        out.push_str("        acc\n    }\n\n");
        selectors.push(format!("fixed_{stem}()"));
    }
    out.push_str("    pub fn sweep(sel: u64, x: u64, y: u64, z: u64) -> u64 {\n        match sel {\n");
    for (index, call) in selectors.iter().enumerate() {
        out.push_str(&format!("            {index} => {call},\n"));
    }
    out.push_str("            _ => 0,\n        }\n    }\n}\n\n");
    out.push_str(&format!(
        "#[cfg(not(target_arch = \"aarch64\"))]\npub mod vn {{\n    pub const SELECTORS: u64 = {count};\n\n    pub fn sweep(sel: u64, x: u64, y: u64, z: u64) -> u64 {{\n        sel ^ x ^ y ^ z\n    }}\n}}\n",
        count = selectors.len()
    ));
    out
}

impl Gen {
    pub fn neon_items(&mut self) -> String {
        let mut pool = TYPES.to_vec();
        let types: Vec<Vt> = (0..NEON_TYPES_PER_PROGRAM)
            .map(|_| pool.remove(self.neon.index(pool.len())))
            .collect();
        module(&mut self.neon, &types)
    }

    pub fn neon_stmt(&mut self) -> Stmt {
        let a = self.neon.next_u64();
        let b = self.neon.next_u64();
        let z = self.neon.next_u64();
        let rotate = self.neon.between(1, 63);
        let inputs = format!("let x: u64 = *h ^ {a:#x}; let y: u64 = x.rotate_left({rotate}) ^ {b:#x};");
        let line = if self.neon.chance(NEON_SWEEP_ALL_PER_MILLE) {
            format!("{{ {inputs} for sel in 0..vn::SELECTORS {{ *h = mix(*h, vn::sweep(sel, x ^ sel, y, {z:#x})); }} }}")
        } else {
            let selector = self.neon.index(NEON_TYPES_PER_PROGRAM * 2);
            format!("{{ {inputs} *h = mix(*h, vn::sweep({selector}, x, y, {z:#x})); }}")
        };
        Stmt::line(line, Vec::new())
    }
}
