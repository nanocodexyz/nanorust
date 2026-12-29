import Kernels.A64
import Kernels.U256Add
import Std.Tactic.BVDecide

namespace Kernels.U256Sub

open Kernels.A64
open Kernels.U256Add (pack)

def aarch64 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : BitVec 256 :=
  let (r0, f0) := subs a0 b0
  let (r1, f1) := sbcs a1 b1 f0
  let (r2, f2) := sbcs a2 b2 f1
  let r3 := sbc a3 b3 f2
  pack r0 r1 r2 r3

theorem aarch64_eq_spec (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    aarch64 a0 a1 a2 a3 b0 b1 b2 b3 = pack a0 a1 a2 a3 - pack b0 b1 b2 b3 := by
  simp only [aarch64, pack, subs, sbcs, sbc, addsFlags, wideSum, carryIn]
  bv_decide

end Kernels.U256Sub
