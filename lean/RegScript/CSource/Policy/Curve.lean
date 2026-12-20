namespace RegScript.CSource.Curves

inductive Operand where | key | signature | message

structure Verify where
  signatureFactor : Nat
  messageWidth : Nat
  limbWidth : Nat
  factor : Nat
  bias : Nat
  fixedLimbWidth : Nat
  fixedBase : Nat
  fixedWidthFactor : Nat
  fixedLimbFactor : Nat
  secpPrice : Nat
  p521Price : Nat
  first : Operand
  second : Operand
  third : Operand

structure Load where
  maxId : Nat
  secpWidth : Nat
  p521Width : Nat
  maxWidth : Nat
  fields : Nat
  fieldFactor : Nat

end RegScript.CSource.Curves
