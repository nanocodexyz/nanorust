import Kernels.A64
import Std.Tactic.BVDecide

namespace Kernels.U256Add

open Kernels.A64

def pack (x0 x1 x2 x3 : BitVec 64) : BitVec 256 :=
  x3 ++ x2 ++ x1 ++ x0

def spec (a b : BitVec 256) : BitVec 256 :=
  a + b

def aarch64 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : BitVec 256 :=
  let (r0, c0) := adds a0 b0
  let (r1, c1) := adcs a1 b1 c0
  let (r2, c2) := adcs a2 b2 c1
  let r3 := adc a3 b3 c2
  pack r0 r1 r2 r3

theorem aarch64_eq_spec (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    aarch64 a0 a1 a2 a3 b0 b1 b2 b3 = spec (pack a0 a1 a2 a3) (pack b0 b1 b2 b3) := by
  simp only [aarch64, spec, pack, adds, adcs, adc, wideSum, carryIn]
  bv_decide

end Kernels.U256Add
