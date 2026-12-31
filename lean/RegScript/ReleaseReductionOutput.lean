import RegScript.ReleaseReduction
import RegScript.ReleaseFieldOps

namespace RegScript.ReleaseReduction
open CSource

def output (rhs flags : UInt8) (left right : List UInt8) : Option (List UInt8) := do
  let mode ← decode (flags.toNat / 8 % 16)
  let other := if flags.toNat < 128 then List.replicate left.length rhs else right
  let total ← reduce mode left other
  (ReleaseFieldOps.fixed total (flags.toNat % 8 + 1)).map List.reverse

/-- The native reduction returns a uint32_t to the checked word writer. -/
def writeResult (rhs flags : UInt8) (left right : List UInt8) : Option (List UInt8) := do
  let mode ← decode (flags.toNat / 8 % 16)
  let other := if flags.toNat < 128 then List.replicate left.length rhs else right
  let total ← reduce mode left other
  WordStore.serialize true total.toUInt32.toUInt64 (flags.toNat % 8 + 1).toUInt8

theorem writeResult_eq (rhs flags : UInt8) (left right : List UInt8) :
    writeResult rhs flags left right = output rhs flags left right := by
  unfold writeResult output
  cases tag : decode (flags.toNat / 8 % 16) with
  | none => rfl
  | some mode =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases got : reduce mode left (if flags.toNat < 128 then List.replicate left.length rhs else right) with
    | none => rfl
    | some total =>
      have room := (bounded got).2
      have size : (flags.toNat % 8 + 1).toUInt8.toNat = flags.toNat % 8 + 1 :=
        UInt8.toNat_ofNat_of_lt' (by change _ < 256;omega)
      have exact32 : total.toUInt32.toNat = total :=
        UInt32.toNat_ofNat_of_lt' (by change _ < 2^32;exact room)
      simp only [Option.bind_some,ReleaseFieldOps.serialize_le,UInt32.toNat_toUInt64,exact32,size]

#guard output 0 0 [255,1] [] == none
#guard output 0 1 [255,1] [] == some [0,1]
#guard output 0 128 [255,1] [0] == none
#guard output 0 161 [255] [255] == some [1,254]
#guard output 0 48 [] [] == none
#guard output 0 47 [] [] == some (List.replicate 8 0)

end RegScript.ReleaseReduction
