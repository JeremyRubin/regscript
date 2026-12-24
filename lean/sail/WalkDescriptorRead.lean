import WalkDescriptorReader

/-! Link rs_uleb32 and rs_byte to the parser's reads on Fin 256 lists.
  A failed ULEB read may have advanced the cursor. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel dest pc reader slot i j n value size : Nat}
  {xs ys tail : ReleaseDirectory.Wire} {b : Compute.Byte}
  {result : Option (Nat × ReleaseDirectory.Wire)} {word byte addr : Nat}
  {program : List UInt8} {dir : ReleaseControl.Directory}
  {field : ReleaseDirectory.Descriptor} {fields : List ReleaseDirectory.Descriptor}

theorem FieldReader.uleb (leaf : Link.Leaf text reader ulebBytes)
    (bounds : FieldBounds domain v origin len) (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel reader w m) (link : w 1 = address pc)
    (rd : w 10 = programReader v) (out : w 11 = dest)
    (place : FieldSlot v dest 4) :
    ∃ t a, Link.AtPC text domain s (fuel+54) pc t a ∧ Preserved w t ∧
      t 10 = (if (RegScript.Header.readU32 xs).isSome then 1 else 0) ∧
      FieldResult v m a origin len dest 4 (RegScript.Header.readU32 xs) := by
  obtain ⟨room, separate, apart⟩ := place.separate bounds
  obtain ⟨t, a, abi, status, back, _, same, written⟩ :=
    operand_word leaf hit link rd out bounds.header bounds.program input room separate apart
  have bytes : (ReleaseDirectory.bytes xs).map UInt8.toFin = xs := by
    rw [ReleaseDirectory.bytes, List.map_map]
    exact List.map_id _
  rw [OperandReader.word32, bytes, Option.isSome_map] at status
  refine ⟨t, a, back, abi, status, fun k h d => same k h (.inr d), ?_⟩
  intro n rest ok
  exact written n (ReleaseDirectory.bytes rest) (by rw [OperandReader.word32, bytes, ok]; rfl)

theorem FieldReader.octet (leaf : Link.Leaf text reader rsByteBytes)
    (bounds : FieldBounds domain v origin len) (input : FieldReader v m origin len xs)
    (hit : Link.AtPC text domain s fuel reader w m) (link : w 1 = address pc)
    (rd : w 10 = programReader v) (out : w 11 = dest)
    (place : FieldSlot v dest 1) :
    ∃ t a, Link.AtPC text domain s (fuel+12) pc t a ∧ Preserved w t ∧
      t 10 = (if (ReleaseDirectory.octet xs).isSome then 1 else 0) ∧
      FieldResult v m a origin len dest 1 (ReleaseDirectory.octet xs) := by
  cases xs with
  | nil =>
    obtain ⟨t, abi, zero, back⟩ := operand_eof leaf hit link rd bounds.header input
    exact ⟨t, m, back, abi, zero, fun _ _ _ => rfl, by intro _ _ bad; cases bad⟩
  | cons b rest =>
    obtain ⟨room, separate, apart⟩ := place.separate bounds
    obtain ⟨t, abi, one, back, next, stored⟩ :=
      operand_byte leaf hit link rd out bounds.header bounds.program
        (b := UInt8.ofFin b) (bs := ReleaseDirectory.bytes rest) input
        (by omega) (by omega) (by omega)
    refine ⟨t, _, back, abi, one, ?_, ?_⟩
    · intro k h d
      exact (store_outside _ _ _ _ k d).trans (store_outside _ _ _ _ k h)
    intro n tail ok
    cases ok
    exact ⟨next, stored⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
