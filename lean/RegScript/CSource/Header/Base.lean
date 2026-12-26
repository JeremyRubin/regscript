import Std

namespace RegScript.CSource.BaseScan

inductive VectorOp where
  | skipPrefix | readCount | skipCount

inductive Format where
  | fixed (n : Nat)
  | vector (leading : Nat)

end RegScript.CSource.BaseScan
