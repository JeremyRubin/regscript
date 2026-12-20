namespace RegScript

inductive HashAlgorithm where | sha256 | ripemd160 | sha1
  deriving DecidableEq, Repr

end RegScript

namespace RegScript.RestrictedC.Verifier

namespace ChainSpec

/-- All three words have type unsigned after the C conversions. Keep
their sources so a permutation changes the recovered operation. -/
inductive Word where
  | start | stop | width

abbrev Arguments := Word × Word × Word

end ChainSpec

structure ChainSpec where
  shift : Nat
  mask : Nat
  parts : Nat
  capacity : Nat
  subtract : ChainSpec.Word × ChainSpec.Word
  accelerated : ChainSpec.Arguments
  portable : ChainSpec.Arguments

namespace PathSpec

structure Input where
  shift : Nat
  mask : Nat
  levels : Nat
  leafShift : Nat
  index : Nat × Nat
  marker : UInt8
  factors : Nat × Nat
  capacity : Nat

structure Loop where
  start : Nat
  offset : Nat
  siblingLeft : Bool
  siblingRight : Bool
  shift : Nat
  fromEnd : Nat
  count : Nat

end PathSpec

structure PathSpec where
  input : PathSpec.Input
  initial : UInt8
  leafCount : Nat
  loop : PathSpec.Loop

end RegScript.RestrictedC.Verifier
