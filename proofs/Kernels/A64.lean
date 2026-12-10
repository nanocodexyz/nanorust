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

end Kernels.A64
