import Std

namespace RegScript.CSource.BaseScan

inductive VectorOp where
  | skipPrefix | readCount | skipCount

inductive Arm where
  | vector (leading : Nat)
  | equal (literalTag : UInt8)

inductive Format where
  | fixed (n : Nat) | special (arm : Arm)

end RegScript.CSource.BaseScan
