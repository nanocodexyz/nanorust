import Kernels.A64
import Kernels.U256Add
import Std.Tactic.BVDecide

namespace Kernels.U256Shift

open Kernels.A64
open Kernels.U256Add (pack)

def wide : BitVec 64 :=
  ~~~255#64

def shl (a0 a1 a2 a3 s : BitVec 64) : BitVec 256 :=
  let inv := ~~~s
  let w0 := lslv a0 s
  let w1 := lslv a1 s ||| lsrv (a0 >>> 1) inv
  let w2 := lslv a2 s ||| lsrv (a1 >>> 1) inv
  let w3 := lslv a3 s ||| lsrv (a2 >>> 1) inv
  let f := ands s 64#64
  let x0 := csel .ne f 0 w0
  let x1 := csel .ne f w0 w1
  let x2 := csel .ne f w1 w2
  let x3 := csel .ne f w2 w3
  let g := ands s 128#64
  let y0 := csel .ne g 0 x0
  let y1 := csel .ne g 0 x1
  let y2 := csel .ne g x0 x2
  let y3 := csel .ne g x1 x3
  let h := ands s wide
  pack (csel .ne h 0 y0) (csel .ne h 0 y1) (csel .ne h 0 y2) (csel .ne h 0 y3)

def shiftRight (a0 a1 a2 a3 s : BitVec 64) (top fill : BitVec 64) : BitVec 256 :=
  let inv := ~~~s
  let w0 := lsrv a0 s ||| lslv (a1 <<< 1) inv
  let w1 := lsrv a1 s ||| lslv (a2 <<< 1) inv
  let w2 := lsrv a2 s ||| lslv (a3 <<< 1) inv
  let f := ands s 64#64
  let x0 := csel .ne f w1 w0
  let x1 := csel .ne f w2 w1
  let x2 := csel .ne f top w2
  let x3 := csel .ne f fill top
  let g := ands s 128#64
  let y0 := csel .ne g x2 x0
  let y1 := csel .ne g x3 x1
  let y2 := csel .ne g fill x2
  let y3 := csel .ne g fill x3
  let h := ands s wide
  pack (csel .ne h fill y0) (csel .ne h fill y1) (csel .ne h fill y2) (csel .ne h fill y3)

def shr (a0 a1 a2 a3 s : BitVec 64) : BitVec 256 :=
  shiftRight a0 a1 a2 a3 s (lsrv a3 s) 0

def sar (a0 a1 a2 a3 s : BitVec 64) : BitVec 256 :=
  shiftRight a0 a1 a2 a3 s (asrv a3 s) (a3.sshiftRight 63)

theorem shl_eq_spec (a0 a1 a2 a3 s : BitVec 64) :
    shl a0 a1 a2 a3 s = pack a0 a1 a2 a3 <<< s := by
  simp only [shl, pack, wide, lslv, lsrv, ands, csel, Cond.holds]
  bv_decide

theorem shr_eq_spec (a0 a1 a2 a3 s : BitVec 64) :
    shr a0 a1 a2 a3 s = pack a0 a1 a2 a3 >>> s := by
  simp only [shr, shiftRight, pack, wide, lslv, lsrv, ands, csel, Cond.holds]
  bv_decide

theorem sar_eq_spec (a0 a1 a2 a3 s : BitVec 64) :
    sar a0 a1 a2 a3 s = (pack a0 a1 a2 a3).sshiftRight' s := by
  simp only [sar, shiftRight, pack, wide, lslv, lsrv, asrv, ands, csel, Cond.holds]
  bv_decide

end Kernels.U256Shift
