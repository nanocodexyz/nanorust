namespace Kernels.A64

def carryIn (carry : Bool) : BitVec 65 :=
  (BitVec.ofBool carry).zeroExtend 65

def wideSum (a b : BitVec 64) (carry : Bool) : BitVec 65 :=
  a.zeroExtend 65 + b.zeroExtend 65 + carryIn carry

def adds (a b : BitVec 64) : BitVec 64 × Bool :=
  ((wideSum a b false).truncate 64, (wideSum a b false).msb)

def adcs (a b : BitVec 64) (carry : Bool) : BitVec 64 × Bool :=
  ((wideSum a b carry).truncate 64, (wideSum a b carry).msb)

def adc (a b : BitVec 64) (carry : Bool) : BitVec 64 :=
  (wideSum a b carry).truncate 64

structure Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool

def Flags.none : Flags :=
  { n := false, z := false, c := false, v := false }

def addsFlags (a b : BitVec 64) (carry : Bool) : BitVec 64 × Flags :=
  let wide := wideSum a b carry
  let r := wide.truncate 64
  (r, { n := r.msb, z := r == 0, c := wide.msb, v := a.msb == b.msb && r.msb != a.msb })

def subs (a b : BitVec 64) : BitVec 64 × Flags :=
  addsFlags a (~~~b) true

def sbcs (a b : BitVec 64) (f : Flags) : BitVec 64 × Flags :=
  addsFlags a (~~~b) f.c

def sbc (a b : BitVec 64) (f : Flags) : BitVec 64 :=
  (addsFlags a (~~~b) f.c).1

inductive Cond where
  | eq
  | ne
  | hs
  | lo
  | lt

def Cond.holds : Cond → Flags → Bool
  | .eq, f => f.z
  | .ne, f => !f.z
  | .hs, f => f.c
  | .lo, f => !f.c
  | .lt, f => f.n != f.v

def ccmp (a b : BitVec 64) (imm : Flags) (cond : Cond) (f : Flags) : Flags :=
  let taken := cond.holds f
  let g := (subs a b).2
  { n := if taken then g.n else imm.n
    z := if taken then g.z else imm.z
    c := if taken then g.c else imm.c
    v := if taken then g.v else imm.v }

def cset (cond : Cond) (f : Flags) : Bool :=
  cond.holds f

def csel (cond : Cond) (f : Flags) (x y : BitVec 64) : BitVec 64 :=
  bif cond.holds f then x else y

def cinc (cond : Cond) (f : Flags) (x : BitVec 64) : BitVec 64 :=
  bif cond.holds f then x + 1 else x

def ands (a b : BitVec 64) : Flags :=
  let r := a &&& b
  { n := r.msb, z := r == 0, c := false, v := false }

def lslv (a s : BitVec 64) : BitVec 64 :=
  a <<< (s &&& 63#64)

def lsrv (a s : BitVec 64) : BitVec 64 :=
  a >>> (s &&& 63#64)

def asrv (a s : BitVec 64) : BitVec 64 :=
  a.sshiftRight' (s &&& 63#64)

def mul (a b : BitVec 64) : BitVec 64 :=
  a * b

def umulh (a b : BitVec 64) : BitVec 64 :=
  ((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64

def madd (a b c : BitVec 64) : BitVec 64 :=
  a * b + c

end Kernels.A64
