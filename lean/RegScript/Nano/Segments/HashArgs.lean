import RegScript.CPolicyFrame
import RegScript.ReleaseHashFields
import RegScript.ReleaseMachine

namespace RegScript.NanoBase.WalkHashOps
open ReleaseMachine ReleaseHashFields

/-- The scanner retains the original bytes. Only an extended header
puts a count byte between the width field and the selectors. -/
inductive HashArgs (field : UInt8) : Bytes → Bytes → Prop where
  | short (tags : Bytes) (pos : 32 ≤ field.toNat) (size : field.toNat / 32 = tags.length) :
      HashArgs field tags tags
  | long (count : UInt8) (tags : Bytes) (low : field.toNat < 32)
      (minimal : count.toNat = 0 ∨ 7 < count.toNat) (size : count.toNat = tags.length) :
      HashArgs field (count::tags) tags

theorem HashArgs.framed {wire args rest : Bytes}
    (hit : ReleaseHashFields.frame wire = some (.op args rest)) :
    ∃ field tail tags, args = field::tail ∧ HashArgs field tail tags := by
  unfold ReleaseHashFields.frame at hit
  cases wire with
  | nil => contradiction
  | cons field tail =>
    by_cases short : 32 ≤ field.toNat
    · have bound := field.toNat_lt
      have small : 1 ≤ field.toNat/32 ∧ field.toNat/32 ≤ 7 := by omega
      rw [ReleaseHashFields.inline _ _ short] at hit
      simp only [bind,Option.bind_some,headerSize,if_pos small,Wire.CPolicyFrame.fixed_prefix] at hit
      split at hit <;> try contradiction
      rename_i fit
      simp only [List.length_cons] at fit
      rw [Nat.add_comm 1] at hit
      cases hit
      exact ⟨field,_,tail.take (field.toNat/32),rfl,.short _ short (by simp;omega)⟩
    · have low := Nat.lt_of_not_ge short
      cases tail with
      | nil =>
        have eq := (Prod.mk.inj (split_eq field)).2
        simp [ReleaseHashFields.read,bind,StateT.bind,byte,eq,Nat.div_eq_of_lt low] at hit
      | cons count xs =>
        rw [ReleaseHashFields.extended _ _ _ low] at hit
        split at hit <;> try contradiction
        rename_i minimal
        have large : ¬(1 ≤ count.toNat ∧ count.toNat ≤ 7) := by omega
        simp only [bind,Option.bind_some,headerSize,if_neg large,Wire.CPolicyFrame.fixed_prefix] at hit
        split at hit <;> try contradiction
        rename_i fit
        simp only [List.length_cons] at fit
        rw [Nat.add_comm 2] at hit
        cases hit
        exact ⟨field,_,xs.take count.toNat,rfl,.long count _ low minimal (by simp;omega)⟩

theorem HashArgs.decode {field : UInt8} {tail tags : Bytes} (shape : HashArgs field tail tags) (st : State) :
    ReleaseHashFields.read codeByte {st with code:=field::tail} =
      some ((field.toNat % 32 + 1,tags.length),{st with code:=tags}) := by
  obtain ⟨width,high⟩ := Prod.mk.inj (split_eq field)
  cases shape with
  | short tags pos size =>
    simp [ReleaseHashFields.read,bind,StateT.bind,codeByte,width,high,
      show field.toNat / 32 ≠ 0 by omega,← size]
    rfl
  | long count tags low minimal size =>
    simp [ReleaseHashFields.read,bind,StateT.bind,codeByte,width,high,Nat.div_eq_of_lt low,guard,minimal,← size]
    rfl

end RegScript.NanoBase.WalkHashOps
