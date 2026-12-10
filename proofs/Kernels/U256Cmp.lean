import Kernels.A64
import Kernels.U256Add
import Std.Tactic.BVDecide

namespace Kernels.U256Cmp

open Kernels.A64
open Kernels.U256Add (pack)

def lt (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : Bool :=
  let (_, f0) := subs a0 b0
  let (_, f1) := sbcs a1 b1 f0
  let (_, f2) := sbcs a2 b2 f1
  let (_, f3) := sbcs a3 b3 f2
  cset .lo f3

def eq (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : Bool :=
  let f0 := (subs a0 b0).2
  let f1 := ccmp a1 b1 Flags.none .eq f0
  let f2 := ccmp a2 b2 Flags.none .eq f1
  let f3 := ccmp a3 b3 Flags.none .eq f2
  cset .eq f3

def isZero (a0 a1 a2 a3 : BitVec 64) : Bool :=
  let low := a0 ||| a1
  let high := a2 ||| a3
  cset .eq (subs (low ||| high) 0).2

theorem lt_eq_spec (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    lt a0 a1 a2 a3 b0 b1 b2 b3 = (pack a0 a1 a2 a3).ult (pack b0 b1 b2 b3) := by
  simp only [lt, pack, subs, sbcs, addsFlags, wideSum, carryIn, cset, Cond.holds]
  bv_decide

theorem eq_eq_spec (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    eq a0 a1 a2 a3 b0 b1 b2 b3 = (pack a0 a1 a2 a3 == pack b0 b1 b2 b3) := by
  simp only [eq, pack, subs, ccmp, addsFlags, wideSum, carryIn, cset, Cond.holds, Flags.none]
  bv_decide

theorem isZero_eq_spec (a0 a1 a2 a3 : BitVec 64) :
    isZero a0 a1 a2 a3 = (pack a0 a1 a2 a3 == 0) := by
  simp only [isZero, pack, subs, addsFlags, wideSum, carryIn, cset, Cond.holds]
  bv_decide

end Kernels.U256Cmp
