namespace RegScript.RestrictedC.Verifier

structure ScriptNumberSpec where
  maxWidth : Nat
  magnitudeBytes : Nat
  sign : Nat
  shift : Nat

structure ScriptEncodeSpec where
  shift : Nat
  byteSign : Nat

structure WordBoundarySpec where
  narrow : Nat
  width : Nat
  shortLimit : Nat
  wideLimit : Nat
  compactTag : Nat
  lastFormat : Nat
  capacity : Nat

inductive ByteOperator where | xor | and | or

structure ByteOpSpec where
  divisor : Nat
  fromEnd : Nat
  padA : UInt8
  padB : UInt8
  xor : ByteOperator
  and : ByteOperator
  or : ByteOperator

inductive SignatureOperand where | key | signature | message

structure SchnorrSpec where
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
  first : SignatureOperand
  second : SignatureOperand
  third : SignatureOperand

structure CurveLoadSpec where
  maxId : Nat
  secpWidth : Nat
  p521Width : Nat
  maxWidth : Nat
  fields : Nat
  fieldFactor : Nat

structure TimelockSpec where
  bytes : Nat
  magnitudeMask : Nat
  signMask : Nat
  threshold : Nat
  version : Nat
  disable : Nat
  clock : Nat
  unitsMask : Nat

end RegScript.RestrictedC.Verifier
